-- Prove2me | Definitions.hex_1b.hex_1c.Def_PiBaseB_Ampleness_ExceptionalCurveDegree
-- name    : PiBaseB_Ampleness_ExceptionalCurveDegree
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:36:25.91059+00:00
-- url     : https://prove2.me/theorems/1b1c70db-43c3-5020-9985-b2c20cb47edc
-- title:
--   Exceptional degree and contact on the normalized curve
-- statement:
--   The degree of the exceptional line bundle on the normalized curve is computed from its total contact with the interpolation centers, with the scale of the rational weights included.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Ampleness/ExceptionalCurveDegree.lean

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

namespace PiExponent.ExceptionalCurveDegree
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open PiExponent.SectionZeroIdeal PiExponent.SectionImageIdeal
variable {X Y : Scheme.{0}}

section Curve
open CurveNormalizationModel CurveValuationCenter CurvePlaceCenter
open LocalSectionOrder
variable {E : Type} [Field E] [Algebra ℂ E]
variable (f : E) (hf : Transcendental ℂ f)
variable [FiniteDimensional (IntermediateField.adjoin ℂ {f}) E]

variable (I : X.IdealSheafData) (π : Y ⟶ X)
variable (J : LineBundle Y) (ι : J.sheaf ⟶ O Y)
variable (hJ : PresentsPullbackIdeal I π J ι)
variable (g : parameterCurve f hf ⟶ Y) (hg : I.comap (g ≫ π) ≠ ⊥)

end Curve

theorem _root_.OAI.PiExponent.ExceptionalCurveDegree.General.admissible_degree_eq_neg_contactSum
     (d : OAI.PiExponent.InterpolationDatum)
    {E : Type} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1)
    (f : E) (hf : Transcendental ℂ f) :
    letI := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg f hf
    ∀ (g : CurveNormalizationModel.parameterCurve f hf ⟶ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d),
    CurveNormalizationModel.parameterCurveGenericPoint f hf ≫ g ≫
      _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (Fin.cases y x)).toRingHom) ≫
        _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d →
    ((eulerCharacteristic (CurveNormalizationModel.parameterCurveStructureMap f hf) 1
        ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d).pullback g).sheaf -
      eulerCharacteristic (CurveNormalizationModel.parameterCurveStructureMap f hf) 1
        (structureSheaf (CurveNormalizationModel.parameterCurve f hf)) : ℤ) : ℝ) =
      -((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius : ℝ) *
        _root_.OAI.PiExponent.BlowupCurveMargin.General.contactSum d y x hgen htrdeg := by
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
  let := hfinite f hf
  intro g hgeneric
  let hres := PlaceLocalRing.residue_integral htrdeg.le
  let z : Fin (d.m+1) → E := Fin.cases y x
  let hz := CurveInequality.nonconstant_coordinates z hgen htrdeg
  have hc : Function.Injective d.curveCenters := by
    let i : Fin d.m := ⟨0, by have := d.m_pos; omega⟩
    intro j k h
    exact d.curveCenters_injective i (congrFun h i)
  have h := compactIdeal_degree_eq_neg_contact_sum f hf d.curveCenters hc
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.logCutoff d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).jetPowers
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).jetPowers_pos d.curveJetWeights d.curveJetWeights_pos
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).jetPowers_eq
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.logCutoff_strict d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap d)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart_over d)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exceptionalInclusion d)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exceptional_presents d) g z hz hgeneric hres hfinite
  change _ = -((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius : ℝ) *
    ∑ p ∈ CurveContactFamily.places hfinite z d.curveCenters hz,
      (CurveContactFamily.contact hres hfinite z d.curveCenters hz d.curveJetWeights p : ℝ)
  exact_mod_cast h

end
end PiExponent.ExceptionalCurveDegree

end OAI


