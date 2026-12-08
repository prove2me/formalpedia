-- Prove2me | Definitions.hex_a8.hex_e3.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_HasGoodReductionAt
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_HasGoodReductionAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:46.046737+00:00
-- url     : https://prove2.me/theorems/a8e378e7-1644-5a47-a232-6c3e04a7c1ca
-- title:
--   Abelian variety has good reduction at a prime
-- statement:
--   A predicate saying that for every inertia element at the prime $w$, the Galois action fixes all torsion points whose order is not in $w$.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:122

import Mathlib
import Definitions.hex_41.hex_3b.Def_Common_Arithmetic_AbelianHeights_AbelianVariety_IsInertiaAt
import Definitions.hex_9a.hex_34.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_galoisAct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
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


