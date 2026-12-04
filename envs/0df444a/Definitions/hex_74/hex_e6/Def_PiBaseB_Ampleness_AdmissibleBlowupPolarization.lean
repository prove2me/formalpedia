-- Prove2me | Definitions.hex_74.hex_e6.Def_PiBaseB_Ampleness_AdmissibleBlowupPolarization
-- name    : PiBaseB_Ampleness_AdmissibleBlowupPolarization
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:20:04.937697+00:00
-- url     : https://prove2.me/theorems/74e63973-aba9-5705-b707-c60538711b2e
-- title:
--   Polarizations on the blowup for interpolation
-- statement:
--   The line bundles and their tensor powers encode polynomial degree and the conditions imposed by the jets at the interpolation centers.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Ampleness/AdmissibleBlowupPolarization.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupGeometry
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry NumericalAmpleness
variable (d : OAI.PiExponent.InterpolationDatum)

theorem _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exists_ampleExponent : ∃ a : ℕ, 1 < a ∧ (((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d).pow a).tensor (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)).IsAmple :=
  PiExponentSeshadri.BlowupGluing.exists_ample_exceptional_power_gt_one
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal_support_ne_top d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane_ample d)

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.ampleExponent : ℕ := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exists_ampleExponent d).choose

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H : LineBundle (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d) := ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d).pow (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.ampleExponent d)).tensor (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)

theorem _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H_ample : (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H d).IsAmple := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exists_ampleExponent d).choose_spec.2

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.interpolationBundle : LineBundle (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d) := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d).tensor (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.uniformMargin : ℝ := BlowupCurveMargin.marginCoefficient (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.ampleExponent d) d.sigma

end PiExponent.AdmissibleBlowupGeometry

end

end OAI


