-- Prove2me | Definitions.hex_9d.hex_df.Def_EffectiveMordell_Arithmetic_CurveHeights_Plane_v2
-- name    : EffectiveMordell_Arithmetic_CurveHeights_Plane_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:12.971511+00:00
-- url     : https://prove2.me/theorems/9ddf97ee-05c5-50d6-9313-9070ae3a176a
-- title:
--   Effective height bound for plane curves
-- statement:
--   A Prop: for a polynomial in two variables over a number field of bounded degree, degree and coefficient height, whose curve has genus at least 2, rational points satisfy an explicit height bound.
-- source:
--   alpo.ge/statements_only, EffectiveMordell.lean:47

import Mathlib
import Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight
import Definitions.hex_19.hex_70.Def_Common_Arithmetic_PlaneModel_HasLargeHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveMordell
noncomputable section
namespace Arithmetic.CurveHeights
open NumberField Polynomial

def Plane : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Common.Arithmetic.PlaneModel.AlgebraicNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    Common.Arithmetic.PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, Common.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      Common.AbcStatement.absoluteLogHeight (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)


