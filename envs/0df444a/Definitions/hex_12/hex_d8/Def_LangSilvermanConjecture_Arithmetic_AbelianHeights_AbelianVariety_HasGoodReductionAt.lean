-- Prove2me | Definitions.hex_12.hex_d8.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_HasGoodReductionAt
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_HasGoodReductionAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:28.472676+00:00
-- url     : https://prove2.me/theorems/12d875f6-b37d-5f9e-a0e0-075d6c52b94d
-- title:
--   Abelian variety has good reduction at a prime
-- statement:
--   A predicate saying that for every inertia element at the prime $w$, the Galois action fixes all torsion points whose order is not in $w$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:175

import Mathlib
import Definitions.hex_41.hex_3b.Def_Common_Arithmetic_AbelianHeights_AbelianVariety_IsInertiaAt
import Definitions.hex_e2.hex_ca.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_galoisAct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]
section NumberField
variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

def HasGoodReductionAt (A : AbelianVariety K) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x), Common.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt w γ →
    ∀ (n : ℕ) (P : A.geometricPoints), (n : 𝓞 K) ∉ w.asIdeal → n • P = 0 → A.galoisAct γ hγ P = P


