-- Prove2me | Definitions.hex_29.hex_0d.Def_SharpMordellConjecture_Arithmetic_MilnorWood_HasUnitMass
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_HasUnitMass
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:31.879265+00:00
-- url     : https://prove2.me/theorems/290d3b9b-b7a8-5982-9698-6b1a56c5561c
-- title:
--   Unit mass condition for a form
-- statement:
--   A predicate that a form is a ratio of elements times a derivative to the power $m$, with an integral over complex points of a certain norm sum at most 1.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:95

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

def HasUnitMass (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) (σ : F →+* ℂ) : Prop := ∃ φ a b : A, b ≠ 0 ∧
  b.1 * η = a.1 * LaurentSeries.derivative F φ.1 ^ m ∧
    ∫⁻ T : ℂ, ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ ∧ x φ = T}, ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) ≤ 1


