-- Prove2me | Definitions.hex_09.hex_37.Def_PiBaseB_Ampleness_AdmissibleCurveModelDegrees
-- name    : PiBaseB_Ampleness_AdmissibleCurveModelDegrees
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:45:40.921448+00:00
-- url     : https://prove2.me/theorems/09378edf-7a6f-563f-9ecc-a9e75f6b0c55
-- title:
--   Degree data extracted from a curve model
-- statement:
--   Given the normalized model and its generic coordinates, this construction supplies the degrees required for the numerical curve inequality.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Ampleness/AdmissibleCurveModelDegrees.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
import Definitions.hex_8f.hex_bf.Def_PiBaseB_Ampleness_AdmissibleBlowupMargin
import Definitions.hex_74.hex_e6.Def_PiBaseB_Ampleness_AdmissibleBlowupPolarization
import Definitions.hex_e9.hex_49.Def_PiBaseB_Ampleness_BlowupCurveMargin
import Definitions.hex_1b.hex_1c.Def_PiBaseB_Ampleness_ExceptionalCurveDegree
import Definitions.hex_f4.hex_dd.Def_PiBaseB_Geometry_AdmissibleCurveModel
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleCurveModel
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open AdmissibleBlowupGeometry CurveNormalizationModel
variable (d : OAI.PiExponent.InterpolationDatum)

def _root_.OAI.PiExponent.AdmissibleCurveModel.General.degreeData (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d))
    (r : _root_.OAI.PiExponent.AdmissibleCurveModel.General.ModelData d C) : _root_.OAI.PiExponent.AdmissibleBlowupMargin.General.AffineCurveDegreeData d C := by
  letI := r.field
  letI := r.algebra
  letI := r.essFiniteType
  letI := r.parameterFinite
  letI := r.normalizationFinite
  letI := r.chartIso
  let y := r.coordinates 0
  let x := fun i : Fin d.m => r.coordinates i.succ
  have htuple : (Fin.cases y x : Fin (d.m+1) → r.E) = r.coordinates := by
    funext i
    cases i using Fin.cases <;> rfl
  have hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → r.E)) = ⊤ := by
    rw [htuple]
    exact r.coordinates_generate
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ r.E r.trdeg_one
  have hA : (NumericalAmpleness.curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d) C : ℝ) =
      ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius : ℝ) * _root_.OAI.PiExponent.BlowupCurveMargin.General.poleDegree d y x r.trdeg_one := by
    change _ = ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius : ℝ) *
      CurveContactSum.weightedDegree hfinite (Fin.cases y x) d.curveDegreeWeights
    rw [htuple]
    exact CurveNormalizedDegreeTransfer.weighted_curveDegree
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d) r.coordinates (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.constantIndex d)
      ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_constant d.curveDegreeWeights_pos)
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.coordinateIndex d) ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_coordinate d.curveDegreeWeights_pos)
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H_ample d) C r.parameter r.parameter_transcendental
      r.normalization r.normalization_over r.chart r.chart_nonempty
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) r.generic_coordinates d.curveDegreeWeights d.curveDegreeWeights_pos
      (by exact_mod_cast (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius_pos) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).degreePowers
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).degreePowers_eq (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.pureIndex d)
      ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_pure d.curveDegreeWeights_pos)
      ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).budget d.curveDegreeWeights_pos) hfinite
  have hgeneric : parameterCurveGenericPoint r.parameter r.parameter_transcendental ≫
      (r.normalization ≫ C.embedding) ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (Fin.cases y x)).toRingHom) ≫
        _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d := by
    have heval : (MvPolynomial.aeval r.coordinates).toRingHom =
        MvPolynomial.eval₂Hom (algebraMap ℂ r.E) r.coordinates := by
      apply RingHom.ext
      intro P
      exact MvPolynomial.aeval_def r.coordinates P
    rw [htuple, heval]
    simpa only [Category.assoc, CurveMonomialMap.genericMonomialMap, _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart] using
      r.generic_coordinates
  have hJ : (NumericalAmpleness.curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d) C : ℝ) =
      -((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius : ℝ) * _root_.OAI.PiExponent.BlowupCurveMargin.General.contactSum d y x hgen r.trdeg_one := by
    have hd := CurveNormalizedDegreeTransfer.curveDegree_eq_normalized
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H_ample d) C r.parameter r.parameter_transcendental
      r.normalization r.normalization_over r.chart r.chart_nonempty (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)
    have hn := _root_.OAI.PiExponent.ExceptionalCurveDegree.General.admissible_degree_eq_neg_contactSum
      d y x hgen r.trdeg_one r.parameter r.parameter_transcendental
      (r.normalization ≫ C.embedding) hgeneric
    exact (congrArg (fun n : ℤ => (n : ℝ)) hd).trans hn
  exact { E := r.E
          field := r.field
          algebra := r.algebra
          essFiniteType := r.essFiniteType
          y := y
          x := x
          coordinates_generate := hgen
          trdeg_one := r.trdeg_one
          hyperplane_degree := hA
          exceptional_degree := hJ }

end PiExponent.AdmissibleCurveModel

end

end OAI


