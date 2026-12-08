-- Prove2me | Definitions.hex_cc.hex_36.Def_SharpMordellConjecture_Arithmetic_MilnorWood_PolarFormsLe
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_PolarFormsLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:50.025801+00:00
-- url     : https://prove2.me/theorems/cc36df88-a06e-52d4-a982-21a6a743ae52
-- title:
--   Polar forms have bounded height
-- statement:
--   A predicate bounding by $h$ the sum of log-sizes of leading coefficients over all places, for families of polar forms that are normalized (unit mass at infinite places, integral at finite places).
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:222

import Mathlib
import Definitions.hex_29.hex_0d.Def_SharpMordellConjecture_Arithmetic_MilnorWood_HasUnitMass
import Definitions.hex_39.hex_b9.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsIntegralForm
import Definitions.hex_81.hex_40.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsPolarForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def PolarFormsLe [NumberField F] (m : ℕ) (χ : Fin n → A →ₐ[F] F) (h : ℝ) : Prop :=
  ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
    (∀ v, IsPolarForm m χ (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass m A (η v) σ) →
    (∀ v, IsPolarForm m χ (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ IsIntegralForm m A (θ v) v.1) →
    {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
      ∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +
        ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h


