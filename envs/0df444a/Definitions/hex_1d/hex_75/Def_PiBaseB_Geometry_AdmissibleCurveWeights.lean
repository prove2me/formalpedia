-- Prove2me | Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights
-- name    : PiBaseB_Geometry_AdmissibleCurveWeights
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T09:58:23.033667+00:00
-- url     : https://prove2.me/theorems/1d75714f-0eef-51a8-9805-6d11f464998a
-- title:
--   Weights and interpolation centers for the curve construction
-- statement:
--   The data specify positive rational weights, separated growth, volume inequalities, and interpolation centers whose coordinates are pairwise distinct. They determine the weight of a monomial in the source polynomial space and the weight of a prescribed jet at each center.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Geometry/AdmissibleCurveWeights.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

open OAI OAI.PiExponent

/-- Geometric input for separated-weight interpolation. The centers are independent
of the weights and need only be distinct in each coordinate. -/
structure OAI.PiExponent.InterpolationDatum where
  m : ℕ
  K : ℕ
  m_pos : 1 ≤ m
  w0 : ℚ
  v0 : ℚ
  theta : ℚ
  sigma : ℚ
  w0_pos : 0 < (w0 : ℝ)
  v0_pos : 0 < (v0 : ℝ)
  theta_pos : 0 < (theta : ℝ)
  sigma_pos : 0 < (sigma : ℝ)
  rationalWeight : ℕ → ℚ
  x : ℕ → ℝ
  cast_rationalWeight : ∀ i, (rationalWeight i : ℝ) = x i
  x_zero : x 0 = 1
  x_one_le : ∀ i, 1 ≤ x i
  weight_growth : PiExponentApprox.SeparatedWeightGrowth m
    (PiExponentApprox.weightSeparationFactor m (interpolationSeparationConstant m sigma)
      w0 v0 theta) x
  sigma_volume : (1 + 3 * (sigma : ℝ)) ^ (m + 1) *
    ((K : ℝ) * ((w0 : ℝ) / v0) * (theta : ℝ) ^ m) < 1
  sigma_centers : (1 + 3 * (sigma : ℝ)) ^ m * ((K : ℝ) * (theta : ℝ) ^ m) < 1
  sigma_theta : (1 + (sigma : ℝ)) * (theta : ℝ) < 1
  curveCenters : Fin K → Fin m → ℂ
  curveCenters_injective : ∀ i, Function.Injective (fun j => curveCenters j i)

namespace OAI.PiExponent.InterpolationDatum
noncomputable section
open scoped BigOperators
variable (d : InterpolationDatum)

theorem rationalWeight_pos (i : ℕ) : 0 < d.rationalWeight i := by
  have h : (0 : ℝ) < d.rationalWeight i := by rw [d.cast_rationalWeight]; linarith [d.x_one_le i]
  exact_mod_cast h

def curveDegreeWeights : Fin (d.m + 1) → ℚ :=
  Fin.cases d.w0 (fun i => d.rationalWeight (i.val + 1))

def curveJetWeights : Fin (d.m + 1) → ℚ :=
  Fin.cases d.v0 (fun i => d.rationalWeight (i.val + 1) / d.theta)

@[simp] lemma curveDegreeWeights_succ (i : Fin d.m) :
    d.curveDegreeWeights i.succ = d.rationalWeight (i.val + 1) := rfl

lemma curveDegreeWeights_pos (i : Fin (d.m + 1)) : 0 < d.curveDegreeWeights i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact_mod_cast d.w0_pos
  · simpa only [curveDegreeWeights_succ] using d.rationalWeight_pos (i.val + 1)

lemma curveJetWeights_pos (i : Fin (d.m + 1)) : 0 < d.curveJetWeights i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact_mod_cast d.v0_pos
  · exact div_pos (d.rationalWeight_pos _) (by exact_mod_cast d.theta_pos)

end
end OAI.PiExponent.InterpolationDatum


