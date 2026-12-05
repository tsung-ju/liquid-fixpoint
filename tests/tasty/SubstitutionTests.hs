{-# LANGUAGE OverloadedStrings #-}

module SubstitutionTests (tests) where

import Data.List (elemIndex)
import qualified Data.HashMap.Strict as M
import qualified Data.HashSet as S
import Language.Fixpoint.Types
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck (Gen, QuickCheckTests(..), elements, forAll, oneof, testProperty, (===))

tests :: TestTree
tests = testGroup "Substitution"
  [ testCase "incoming free sort index stays free under repeated abstractions" $ do
      let x = FObj "x"
          body = FAbs 0 (FFunc (FVar 0) (FAbs 0 (FApp (FVar 0) x)))
      case sortSubst (mkSortSubst [("x", FVar 0)]) body of
        FAbs i (FFunc a (FAbs j (FApp b actual))) -> do
          assertBool "distinct binders" (i /= 0 && j /= 0 && i /= j)
          (a, b, actual) @?= (FVar i, FVar j, FVar 0)
        result -> assertFailure (show result)
  , testCase "unrelated or closed substitutions keep the original binder" $ do
      let x = FObj "x"
          closed = FAbs 0 (FVar 0)
          theta = mkSortSubst [("x", closed), ("unused", FVar 0)]
      sortSubst theta (FAbs 0 x) @?= FAbs 0 closed
      sortSubst theta (FAbs 0 (FVar 0)) @?= FAbs 0 (FVar 0)
  , testCase "identity substitution preserves shadowed binder names" $ do
      let x = FObj "x"
          t = FAbs 0 (FAbs 0 (FApp (FVar 0) x))
      substSort FObj t @?= t
      sortSubst (mkSortSubst [("unused", FVar 0)]) t @?= t
  , testCase "freshening respects free siblings and nested binder names" $ do
      let x = FObj "x"
          body = FFunc (FVar 1) (FAbs 0 (FAbs 2 (FFunc (FVar 0) (FVar 2))))
          t = FApp x body
      case sortSubst (mkSortSubst [("x", FVar 0)]) t of
        FApp image (FFunc sibling (FAbs i (FAbs j refs))) -> do
          assertBool "fresh binders" (i `notElem` [0,1] && j `notElem` [0,1,i])
          (image, sibling, refs) @?= (FVar 0, FVar 1, FFunc (FVar i) (FVar j))
        result -> assertFailure (show result)
  , localOption (QuickCheckTests 1000) $ testProperty "simultaneous substitution respects lexical scope" $
      forAll (sortTree 4) $ \t -> forAll (sortTree 3) $ \a -> forAll (sortTree 3) $ \b ->
        let image x = if x == "a" then a else b
        in scoped (Leaf . FObj) [] (substSort image t) === scoped (scoped (Leaf . FObj) [] . image) [] t
  , testCase "type application exposes its term and leaves its sort alone" $ do
      let body = ETApp (EVar "x") (FObj "x") :: Expr
      syms body @?= S.singleton "x"
      subst1 body ("x", EVar "actual") @?= ETApp (EVar "actual") (FObj "x")
  , testCase "freshInNS can pass an occupied machine-sized suffix" $ do
      let limit = toInteger (maxBound :: Int)
          b = intSymbol "a" (limit - 1)
          occupied = intSymbol "a" limit
      snd (freshInNS b (S.fromList [b, occupied])) @?= intSymbol "a" (limit + 1)
  , testCase "type application and abstraction both expose term occurrences" $ do
      let body = ETAbs (ETApp (EVar "x") (FObj "x")) "x" :: Expr
      syms body @?= S.singleton "x"
      subst1 body ("x", EVar "actual") @?= ETAbs (ETApp (EVar "actual") (FObj "x")) "x"
  , testCase "a term image cannot lose a free sort name under a type abstraction" $ do
      let image = ECst (EVar "v") (FObj "a")
          body = ETAbs (EApp (ECst (EVar "x") (FObj "a")) (EVar "x")) "a" :: Expr
      case subst1 body ("x", image) of
        ETAbs out z -> do
          assertBool "fresh sort name" (z /= "a")
          out @?= EApp (ECst image (FObj z)) image
        _ -> assertFailure "expected type abstraction"
  , testCase "KVar ranges introduced by term substitution retain their free sorts" $ do
      let image = ECst (EVar "v") (FObj "a")
          body = ETAbs (PKVar "p" (M.singleton "key" (FObj "a")) mempty) "a" :: Expr
      case subst1 body ("x", image) of
        ETAbs (PKVar _ ts su) z -> do
          assertBool "fresh sort name" (z /= "a")
          M.lookup "key" ts @?= Just (FObj z)
          M.lookup "x" (fromKVarSubst su) @?= Just image
        _ -> assertFailure "expected KVar under a type abstraction"
  , testCase "a fresh type binder can follow an occupied machine-sized suffix" $ do
      let limit = toInteger (maxBound :: Int)
          b = intSymbol "a" (limit - 1)
          occupied = intSymbol "a" limit
          image = ETApp (EVar "v") (FFunc (FObj b) (FObj occupied))
          body = ETAbs (ETApp (EVar "x") (FObj b)) b :: Expr
          fresh = intSymbol "a" (limit + 1)
      subst1 body ("x", image) @?= ETAbs (ETApp image (FObj fresh)) fresh
  ]

data Scoped = Leaf Sort | Bound Int | Abs Scoped | Fun Scoped Scoped | App Scoped Scoped
  deriving (Eq, Show)

-- | @scoped f env s@ constructs a scoped tree of a @s@ replacing every
-- occurrence of `FObj x` with `f x`.
scoped :: (Symbol -> Scoped) -> [Int] -> Sort -> Scoped
scoped obj env (FAbs i t)  = Abs (scoped obj (i:env) t)
scoped obj env (FFunc a b) = Fun (scoped obj env a) (scoped obj env b)
scoped obj env (FApp a b)  = App (scoped obj env a) (scoped obj env b)
scoped _   env t@(FVar i)  = maybe (Leaf t) Bound (elemIndex i env)
scoped obj _   (FObj x)    = obj x
scoped _   _   t           = Leaf t

sortTree :: Int -> Gen Sort
sortTree 0 = elements [FObj "a", FObj "b", FVar (-1), FVar 0, FVar 1, FInt]
sortTree n = oneof [sortTree 0, FAbs <$> elements [-1,0,1] <*> sub, FFunc <$> sub <*> sub, FApp <$> sub <*> sub]
  where sub = sortTree (n-1)
