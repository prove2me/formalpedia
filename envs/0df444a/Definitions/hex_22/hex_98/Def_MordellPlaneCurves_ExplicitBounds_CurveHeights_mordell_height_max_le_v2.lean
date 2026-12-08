-- Prove2me | Definitions.hex_22.hex_98.Def_MordellPlaneCurves_ExplicitBounds_CurveHeights_mordell_height_max_le_v2
-- name    : MordellPlaneCurves_ExplicitBounds_CurveHeights_mordell_height_max_le_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:10.978125+00:00
-- url     : https://prove2.me/theorems/2298ece0-ac08-55a5-9dae-555fbf9bdf51
-- title:
--   Explicit bound on heights of points on plane curves
-- statement:
--   For a plane curve over a number field defined by a polynomial of bounded degree and coefficient height, with a large-height condition, every rational point has coordinate heights bounded by an explicit expression in the degree, field degree, coefficient height and discriminant.
-- source:
--   alpo.ge/statements_only, MordellPlaneCurves.lean:57

import Mathlib
import Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight
import Definitions.hex_19.hex_70.Def_Common_Arithmetic_PlaneModel_HasLargeHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace MordellPlaneCurves
namespace ExplicitBounds.CurveHeights
open NumberField Module

def mordell_height_max_le : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* Common.Arithmetic.PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : Common.Arithmetic.PlaneModel.HasLargeHeight (MvPolynomial.map i G)) (hη : ∀ m, Common.AbcStatement.absoluteLogHeight (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0),
    max (Common.AbcStatement.absoluteLogHeight x) (Common.AbcStatement.absoluteLogHeight y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K)


