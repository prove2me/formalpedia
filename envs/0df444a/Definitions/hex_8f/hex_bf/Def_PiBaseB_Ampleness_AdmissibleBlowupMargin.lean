-- Prove2me | Definitions.hex_8f.hex_bf.Def_PiBaseB_Ampleness_AdmissibleBlowupMargin
-- name    : PiBaseB_Ampleness_AdmissibleBlowupMargin
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:36:00.548941+00:00
-- url     : https://prove2.me/theorems/8fbf0be5-90e1-59b4-a3e4-6be16c6c1a06
-- title:
--   Degree data for curves meeting the affine chart
-- statement:
--   The degree record combines the function-field description of a curve with the numerical equalities used in the uniform margin inequality.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Ampleness/AdmissibleBlowupMargin.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
import Definitions.hex_e9.hex_49.Def_PiBaseB_Ampleness_BlowupCurveMargin
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupMargin
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry NumericalAmpleness
open AdmissibleBlowupGeometry BlowupCurveMargin
variable (d : OAI.PiExponent.InterpolationDatum)

structure _root_.OAI.PiExponent.AdmissibleBlowupMargin.General.AffineCurveDegreeData (C : IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d)) where
  E : Type
  [field : Field E]
  [algebra : Algebra ℂ E]
  [essFiniteType : Algebra.EssFiniteType ℂ E]
  y : E
  x : Fin d.m → E
  coordinates_generate : IntermediateField.adjoin ℂ
    (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤
  trdeg_one : Algebra.trdeg ℂ E = 1
  hyperplane_degree : (curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d) C : ℝ) =
    ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius : ℝ) * _root_.OAI.PiExponent.BlowupCurveMargin.General.poleDegree d y x trdeg_one
  exceptional_degree : (curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d) C : ℝ) =
    -((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius : ℝ) * _root_.OAI.PiExponent.BlowupCurveMargin.General.contactSum d y x coordinates_generate trdeg_one

end PiExponent.AdmissibleBlowupMargin

end

end OAI


