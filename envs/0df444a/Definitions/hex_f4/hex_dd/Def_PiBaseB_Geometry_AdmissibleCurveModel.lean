-- Prove2me | Definitions.hex_f4.hex_dd.Def_PiBaseB_Geometry_AdmissibleCurveModel
-- name    : PiBaseB_Geometry_AdmissibleCurveModel
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:23:21.083291+00:00
-- url     : https://prove2.me/theorems/f4dd47f4-c787-5644-8d2c-5876acb3c150
-- title:
--   Function-field models for curves on the blowup
-- statement:
--   The model records a function field, coordinates, a normalization morphism, and the compatibility of the generic point with the coordinates of the curve.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Geometry/AdmissibleCurveModel.lean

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
namespace PiExponent.AdmissibleCurveModel
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry CurveNormalizationModel
variable (d : OAI.PiExponent.InterpolationDatum)

structure _root_.OAI.PiExponent.AdmissibleCurveModel.General.ModelData (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d)) where
  E : Type
  [field : Field E]
  [algebra : Algebra ℂ E]
  [essFiniteType : Algebra.EssFiniteType ℂ E]
  coordinates : Fin (d.m+1) → E
  coordinates_generate : IntermediateField.adjoin ℂ (Set.range coordinates) = ⊤
  trdeg_one : Algebra.trdeg ℂ E = 1
  parameter : E
  parameter_transcendental : Transcendental ℂ parameter
  [parameterFinite : FiniteDimensional (IntermediateField.adjoin ℂ {parameter}) E]
  normalization : parameterCurve parameter parameter_transcendental ⟶ C.scheme
  [normalizationFinite : IsFinite normalization]
  normalization_over : normalization ≫ C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d =
    parameterCurveStructureMap parameter parameter_transcendental
  chart : C.scheme.Opens
  chart_nonempty : chart ≠ ⊥
  [chartIso : IsIso (normalization ∣_ chart)]
  generic_coordinates : parameterCurveGenericPoint parameter parameter_transcendental ≫
      (normalization ≫ C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) =
    CurveMonomialMap.genericMonomialMap (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.constantIndex d)
      ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_constant d.curveDegreeWeights_pos) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.coordinateIndex d)
      ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_coordinate d.curveDegreeWeights_pos) coordinates

end PiExponent.AdmissibleCurveModel

end

end OAI


