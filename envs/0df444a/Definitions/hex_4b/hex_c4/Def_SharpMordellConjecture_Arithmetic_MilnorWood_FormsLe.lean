-- Prove2me | Definitions.hex_4b.hex_c4.Def_SharpMordellConjecture_Arithmetic_MilnorWood_FormsLe
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_FormsLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:56.754194+00:00
-- url     : https://prove2.me/theorems/4bc40e65-d00e-5383-a99f-a7d5d794b4dc
-- title:
--   Bound on sums of local form terms
-- statement:
--   A predicate that for all choices of pluriform data satisfying archimedean unit mass and finite integrality, the sum of local logs of leading coefficients is at most $h$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:99

import Mathlib
import Definitions.hex_29.hex_0d.Def_SharpMordellConjecture_Arithmetic_MilnorWood_HasUnitMass
import Definitions.hex_39.hex_b9.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsIntegralForm
import Definitions.hex_a4.hex_ca.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsPluriform

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module MeasureTheory
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F : Type} [Field F]

def FormsLe [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop :=
  ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
    (∀ v, IsPluriform m A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass m A (η v) σ) →
    (∀ v, IsPluriform m A (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ IsIntegralForm m A (θ v) v.1) →
    {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
      ∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +
        ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h


