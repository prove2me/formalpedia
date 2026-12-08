-- Prove2me | Definitions.hex_b5.hex_e7.Def_LangSilvermanConjecture_CanonicalHeights_Embedding
-- name    : LangSilvermanConjecture_CanonicalHeights_Embedding
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:17.06301+00:00
-- url     : https://prove2.me/theorems/b5e7ac6f-eb40-5bcb-8fae-98c5232b83a3
-- title:
--   Projective embedding data for an abelian variety
-- statement:
--   A structure giving an open cover indexed by $m$ pieces with sections that satisfy normalization, overlap, multiplicative cocycle and injectivity conditions, encoding a projective embedding used to define heights.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:306

import Mathlib
import Definitions.hex_13.hex_d9.Def_LangSilvermanConjecture_CanonicalHeights_IsMember

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace CanonicalHeights
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive Arithmetic.AbelianHeights
open Arithmetic.AbelianHeights.AbelianVariety (sectionValue)
variable {K : Ground} {A : AbelianVariety K} {m r : ℕ}

structure Embedding (A : AbelianVariety K) (m : ℕ) where
  U : Fin m → A.toOver.left.Opens
  s : ∀ j, Fin m → Γ(A.toOver.left, U j)
  cover : ⨆ j, U j = ⊤
  self : ∀ j, s j j = 1
  inf : ∀ i j, U j ⊓ U i = A.toOver.left.basicOpen (s j i)
  mul : ∀ (R : Type) [Field R] (e : K →+* R) (P : A.points e) i j k, IsMember P (U i) → IsMember P (U j) →
    sectionValue (toMul P).left _ (s j k) = sectionValue (toMul P).left _ (s j i) * sectionValue (toMul P).left _ (s i k)
  inj : ∀ (R : Type) [Field R] (e : K →+* R) (P Q : A.points e) j, IsMember P (U j) → IsMember Q (U j) →
    (∀ i, sectionValue (toMul P).left _ (s j i) = sectionValue (toMul Q).left _ (s j i)) → P = Q


