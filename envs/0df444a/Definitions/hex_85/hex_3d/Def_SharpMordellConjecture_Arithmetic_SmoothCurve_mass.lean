-- Prove2me | Definitions.hex_85.hex_3d.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_mass
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_mass
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:20.805586+00:00
-- url     : https://prove2.me/theorems/853d2819-b2c0-549a-9d90-d28220bfedff
-- title:
--   Mass of a section
-- statement:
--   A lower integral over the complex line of a sum over complex points of the curve, giving a mass of sections $s$ relative to a parameter $t$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:426

import Mathlib
import Definitions.hex_29.hex_0d.Def_SharpMordellConjecture_Arithmetic_MilnorWood_HasUnitMass
import Definitions.hex_3d.hex_79.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_HasValue
import Definitions.hex_be.hex_3e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair
import Definitions.hex_f0.hex_7a.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal
variable {F : Type} [Field F] (C : SmoothCurve F)

def mass (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
  q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ HasValue q.1 t T ∧ HasValue q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)


