-- Prove2me | Definitions.hex_5c.hex_33.Def_PiBaseB_Approximation_AdmissibleMatrixInterpolation
-- name    : PiBaseB_Approximation_AdmissibleMatrixInterpolation
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:23:20.689475+00:00
-- url     : https://prove2.me/theorems/5c3329ce-b521-5e90-8bf9-0859872d46e3
-- title:
--   Weighted polynomials and their interpolation map
-- statement:
--   The source consists of polynomials with the specified weighted support bound. The packet map evaluates the prescribed weighted jet coefficients at the interpolation centers.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Approximation/AdmissibleMatrixInterpolation.lean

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

variable {restrictedBase : ℕ}

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleMatrixInterpolation
open Filter
open PiNormality.RestrictedComparison AdmissibleBlowupGeometry
variable {ν : ℝ} (d : FixedData restrictedBase ν)

section Geometry
variable (d : InterpolationDatum)

def _root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.WeightedPolynomials (n : ℕ) :=
  {P : PiExponentApprox.FramePolynomial d.m //
    WeightedSliceDegree.SupportBound (fun i => (d.curveDegreeWeights i : ℝ))
      ((n : ℝ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius) P}

def _root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.packetMap (n : ℕ) (P : _root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.WeightedPolynomials d n) :=
  fun j : Fin d.K => JetGeometry.rationalCoefficientPacket d.curveJetWeights
    ((n : ℚ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius) (FormalLogJet.formalJet (d.curveCenters j) P.val)

end Geometry

end PiExponent.AdmissibleMatrixInterpolation

end

end OAI


