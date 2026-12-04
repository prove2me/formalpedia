-- Prove2me | Definitions.hex_71.hex_5d.Def_PiBaseB_Geometry_AdmissibleCurveImage
-- name    : PiBaseB_Geometry_AdmissibleCurveImage
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:23:26.744478+00:00
-- url     : https://prove2.me/theorems/715d8927-3a0d-58f8-b155-88e936866753
-- title:
--   The image of a curve in the weighted compactification
-- statement:
--   These constructions relate an integral curve on the blowup to its image under the projection to the compactification.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Geometry/AdmissibleCurveImage.lean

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
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace PiExponent.AdmissibleCurveImage
open AdmissibleBlowupGeometry CurveBlowupImage
variable (d : OAI.PiExponent.InterpolationDatum)

theorem _root_.OAI.PiExponent.AdmissibleCurveImage.General.center_point_isClosed (x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d)
    (hx : x ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support) : IsClosed ({x} : Set (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d)) := by
  change x ∈ ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support : Set (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d)) at hx
  rw [_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal_support d] at hx
  obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.mp hx
  let q := CompactLogJetIdeal.point (d.curveCenters j) ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d
  let : IsClosedImmersion q := CompactJetIdeal.section_isClosedImmersion
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap d) q (by
      dsimp [q]
      rw [Category.assoc, _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart_over, CompactLogJetIdeal.point_section])
  have he : Set.range q = {q z} := by
    ext x
    constructor
    · rintro ⟨z',rfl⟩
      exact congrArg q (Subsingleton.elim z' z)
    · rintro rfl
      exact ⟨z,rfl⟩
  rw [← he]
  exact q.isClosedEmbedding.isClosed_range

theorem _root_.OAI.PiExponent.AdmissibleCurveImage.General.meets_center_complement (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d))
    (hn : ¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ {x}) :
    ∃ c : C.scheme, (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support.compl :=
  exists_image_outside_closed_points (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support (_root_.OAI.PiExponent.AdmissibleCurveImage.General.center_point_isClosed d) hn

instance _root_.OAI.PiExponent.AdmissibleCurveImage.General.projection_restrict_isIso :
    IsIso (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d ∣_ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support.compl) :=
  blowup_restrict_isIso (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.isBlowup d)

abbrev _root_.OAI.PiExponent.AdmissibleCurveImage.General.imageCurve (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d))
    (hn : ¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ {x}) :=
  CurveBlowupImage.imageCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) C hn

def _root_.OAI.PiExponent.AdmissibleCurveImage.General.functionFieldIso (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d))
    (hn : ¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ {x}) :
    (_root_.OAI.PiExponent.AdmissibleCurveImage.General.imageCurve d C hn).scheme.functionField ≅ C.scheme.functionField :=
  imageFunctionFieldIso (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) C hn (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support.compl
    (_root_.OAI.PiExponent.AdmissibleCurveImage.General.meets_center_complement d C hn)

theorem _root_.OAI.PiExponent.AdmissibleCurveImage.General.functionFieldIso_generic (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d))
    (hn : ¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ {x}) :
    Spec.map (_root_.OAI.PiExponent.AdmissibleCurveImage.General.functionFieldIso d C hn).hom ≫
      (_root_.OAI.PiExponent.AdmissibleCurveImage.General.imageCurve d C hn).scheme.fromSpecStalk (genericPoint (_root_.OAI.PiExponent.AdmissibleCurveImage.General.imageCurve d C hn).scheme) ≫
      (_root_.OAI.PiExponent.AdmissibleCurveImage.General.imageCurve d C hn).embedding =
    C.scheme.fromSpecStalk (genericPoint C.scheme) ≫ C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d :=
  imageFunctionFieldIso_generic (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) C hn (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support.compl
    (_root_.OAI.PiExponent.AdmissibleCurveImage.General.meets_center_complement d C hn)

theorem _root_.OAI.PiExponent.AdmissibleCurveImage.General.image_meets_chart (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d))
    (hn : ¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ {x})
    (hm : ∃ c : C.scheme, (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange) :
    ∃ c : (_root_.OAI.PiExponent.AdmissibleCurveImage.General.imageCurve d C hn).scheme,
      (_root_.OAI.PiExponent.AdmissibleCurveImage.General.imageCurve d C hn).embedding c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange := by
  obtain ⟨c,hc⟩ := hm
  refine ⟨CurveBlowupImage.imageMap (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) C hn c, ?_⟩
  simpa only [← Scheme.Hom.comp_apply, CurveBlowupImage.imageMap_comp] using hc

end PiExponent.AdmissibleCurveImage

end

end OAI


