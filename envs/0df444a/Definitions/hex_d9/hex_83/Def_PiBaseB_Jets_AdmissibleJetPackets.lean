-- Prove2me | Definitions.hex_d9.hex_83.Def_PiBaseB_Jets_AdmissibleJetPackets
-- name    : PiBaseB_Jets_AdmissibleJetPackets
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:19:18.655008+00:00
-- url     : https://prove2.me/theorems/d983a309-097c-5471-9b35-ec314802d786
-- title:
--   The polynomial represented by a framed section
-- statement:
--   On the affine chart, a choice of frame converts a section of a tensor power into a polynomial. Its jet coefficients give the entries used for interpolation.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Jets/AdmissibleJetPackets.lean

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
namespace PiExponent.AdmissibleJetPackets
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.AdmissibleBlowupGeometry
open PiExponent.BlowupJetSurjectivity PiExponent.ExceptionalAffineChart
attribute [local irreducible] _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane
  _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal
  AffineJetCoefficientInterface.Frame AffineJetCoefficientInterface.Sections
  AffineJetCoefficientInterface.coefficient
variable (d : OAI.PiExponent.InterpolationDatum)

def _root_.OAI.PiExponent.AdmissibleJetPackets.General.sectionPolynomial (n : ℕ)
    (e : AffineJetCoefficientInterface.Frame (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d)) :
    AffineJetCoefficientInterface.Sections (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) n → PiExponentApprox.FramePolynomial d.m :=
  AffineJetCoefficientInterface.coefficient (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) n e

end PiExponent.AdmissibleJetPackets
end

end OAI


