-- Prove2me | Definitions.hex_39.hex_b9.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsIntegralForm
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_IsIntegralForm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:31.193575+00:00
-- url     : https://prove2.me/theorems/39b96d49-c216-5a93-9127-4c8607e6c048
-- title:
--   Integral form at a place
-- statement:
--   A predicate that at every valuation ring over a given absolute value, there is a function in the curve algebra's fraction field whose log derivative to the $m$ controls the valuation of the form.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:91

import Mathlib
import Definitions.hex_f3.hex_d5.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsPointedCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module MeasureTheory
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F : Type} [Field F]

def IsIntegralForm (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) (v : AbsoluteValue F ℝ) : Prop :=
  ∀ O : ValuationSubring F⸨X⸩, (∀ a, algebraMap F F⸨X⸩ a ∈ O ↔ v a ≤ 1) → ∃ u ∈ Subfield.closure (A : Set F⸨X⸩),
    O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m


