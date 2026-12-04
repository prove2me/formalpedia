-- Prove2me | Definitions.hex_56.hex_bc.Def_PiBaseB_Geometry_AdmissibleCurveInequality
-- name    : PiBaseB_Geometry_AdmissibleCurveInequality
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:12:29.699535+00:00
-- url     : https://prove2.me/theorems/56bcfe83-f4b9-5f2b-8a1f-1c47b91a32d8
-- title:
--   Weighted degrees for the interpolation curve inequality
-- statement:
--   These quantities express the degrees and contact conditions used to test positivity on curves in the blowup.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Geometry/AdmissibleCurveInequality.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights
import Definitions.hex_88.hex_3f.Def_PiBaseB_ResearchRestrictedParameters

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

variable {restrictedBase : ℕ}

open OAI OAI.PiExponent

noncomputable section
open scoped BigOperators
namespace PiNormality.RestrictedParameters.Data

variable {nu Lambda C : ℝ} (d : PiNormality.RestrictedParameters.Data restrictedBase nu Lambda C)

def curveCenters : Fin d.K → Fin d.m → ℂ :=
  fun j i => (j.val : ℂ) *
    MatrixArithmetic.rationalCenters (fun i : Fin d.m => d.p i.val)
      (fun i : Fin d.m => d.q i.val) i

theorem curveCenters_injective (i : Fin d.m) :
    Function.Injective (fun j => d.curveCenters j i) := by
  have hp : (d.p i.val : ℂ) ≠ 0 := by exact_mod_cast (d.approximations i.val).2.1
  have hq : (d.q i.val : ℂ) ≠ 0 := by
    exact_mod_cast (show d.q i.val ≠ 0 by have := (d.approximations i.val).1; omega)
  have hr : MatrixArithmetic.rationalCenters (fun i : Fin d.m => d.p i.val)
      (fun i : Fin d.m => d.q i.val) i ≠ 0 := by
    unfold MatrixArithmetic.rationalCenters
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hp) hq
  intro j l h
  dsimp only [curveCenters] at h
  have he := (mul_right_cancel₀ hr h : (j.val : ℂ) = (l.val : ℂ))
  apply Fin.ext
  exact_mod_cast he

/-- Geometry underlying a tuple of fixed-base approximations to π. -/
def interpolationDatum : InterpolationDatum where
  m := d.m
  K := d.K
  m_pos := d.m_pos
  w0 := d.w0
  v0 := d.v0
  theta := d.base.theta
  sigma := d.sigma
  w0_pos := d.w0_pos
  v0_pos := d.v0_pos
  theta_pos := d.base.theta_pos
  sigma_pos := d.sigma_pos
  rationalWeight := d.rationalWeight
  x := d.x
  cast_rationalWeight := d.cast_rationalWeight
  x_zero := d.x_zero
  x_one_le := d.x_one_le
  weight_growth := d.weight_growth
  sigma_volume := d.sigma_volume
  sigma_centers := d.sigma_centers
  sigma_theta := d.sigma_theta
  curveCenters := d.curveCenters
  curveCenters_injective := d.curveCenters_injective

end PiNormality.RestrictedParameters.Data

namespace OAI.PiExponent.InterpolationDatum
variable (d : InterpolationDatum)

end OAI.PiExponent.InterpolationDatum
end


