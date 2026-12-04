-- Prove2me | Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
-- name    : PiBaseB_Ampleness_AdmissibleBlowupGeometry
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:12:27.638482+00:00
-- url     : https://prove2.me/theorems/989f925a-3166-5223-94eb-d14e49d242e0
-- title:
--   The blowup attached to interpolation centers and weights
-- statement:
--   The separated weights determine a projective compactification. The affine chart identifies the centers on this space and defines the center ideal, its blowup, and the line bundles used to prescribe jets.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Ampleness/AdmissibleBlowupGeometry.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights
attribute [local instance] OAI.PiExponent.WeightedCompactification.affineChartMap_isOpenImmersion

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupGeometry
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open WeightedGeometryScale
variable (d : OAI.PiExponent.InterpolationDatum)

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale : Scale d.curveDegreeWeights d.curveJetWeights :=
  chooseScale d.curveDegreeWeights d.curveJetWeights
    d.curveDegreeWeights_pos d.curveJetWeights_pos

abbrev _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.Index := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).Index
abbrev _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.Index d → Fin (d.m+1) →₀ ℕ := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents
abbrev _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.constantIndex : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.Index d := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).constantIndex d.curveDegreeWeights_pos
abbrev _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.coordinateIndex : Fin (d.m+1) → _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.Index d :=
  (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).coordinateIndex d.curveDegreeWeights_pos
abbrev _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.pureIndex : Fin (d.m+1) → _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.Index d :=
  (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).pureIndex d.curveDegreeWeights_pos

instance _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.index_nonempty : Nonempty (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.Index d) := ⟨_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.constantIndex d⟩

abbrev _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification : Scheme := Proj (WeightedCompactification.imageGrade (R := ℂ) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d))

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d ⟶ Spec (.of ℂ) :=
  WeightedCompactification.projection (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d)

instance _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap_proper : IsProper (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap d) := by
  dsimp [_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap]
  infer_instance

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart : CompactLogJetIdeal.affineSpace d.m ⟶ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d :=
  WeightedCompactification.affineChartMap (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.constantIndex d)
    ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_constant d.curveDegreeWeights_pos)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.coordinateIndex d) ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_coordinate d.curveDegreeWeights_pos)

instance _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart_isOpenImmersion : IsOpenImmersion (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d) := by
  dsimp [_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart]
  infer_instance

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.origin : CompactLogJetIdeal.affineSpace d.m :=
  ⟨WeightedBezout.pointIdeal (0 : Fin (d.m+1) → ℂ),inferInstance⟩

instance _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification_nonempty : Nonempty (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d) := ⟨_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.origin d)⟩
instance _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification_isIntegral : IsIntegral (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d) := by infer_instance
instance _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification_isLocallyNoetherian : IsLocallyNoetherian (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d) :=
  LocallyOfFiniteType.isLocallyNoetherian (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap d)
instance _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification_compact : CompactSpace (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d) :=
  QuasiCompact.compactSpace_of_compactSpace (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap d)

instance _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart_quasiCompact : QuasiCompact (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d) := by infer_instance

theorem _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart_over : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap d =
    CompactLogJetIdeal.structureMap d.m :=
  CurveMonomialMap.affineChartMap_projection (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.constantIndex d)
    ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_constant d.curveDegreeWeights_pos)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.coordinateIndex d) ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_coordinate d.curveDegreeWeights_pos)

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane : LineBundle (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d) := WeightedCompactification.lineBundle (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d)
theorem _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane_ample : (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d).IsAmple :=
  WeightedCompactification.lineBundle_ample (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d)

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.logCutoff : Fin d.m → ℕ :=
  (exists_log_cutoff d.curveJetWeights (d.curveJetWeights_pos 0)).choose

theorem _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.logCutoff_strict (i : Fin d.m) :
    d.curveJetWeights i.succ < (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.logCutoff d i : ℚ) * d.curveJetWeights 0 :=
  (exists_log_cutoff d.curveJetWeights (d.curveJetWeights_pos 0)).choose_spec i

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal : (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d).IdealSheafData :=
  CompactLogJetIdeal.compactIdeal d.curveCenters (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.logCutoff d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).jetPowers (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d)

theorem _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal_support : ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support : Set (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d)) =
    ⋃ j : Fin d.K, Set.range (CompactLogJetIdeal.point (d.curveCenters j) ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d) :=
  CompactLogJetIdeal.support_compactIdeal _ _ _ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).jetPowers_pos _
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart_over d)

theorem _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.origin_ne_center (c : Fin d.m → ℂ) : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.origin d ≠ CompactJetPolynomial.centerPoint c := by
  intro h
  have hx : MvPolynomial.X (0 : Fin (d.m+1)) ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.origin d).asIdeal := by
    change MvPolynomial.aeval (0 : Fin (d.m+1) → ℂ) (MvPolynomial.X 0) = 0
    simp
  rw [h] at hx
  change MvPolynomial.aeval (CompactJetPolynomial.center c) (MvPolynomial.X 0) = 0 at hx
  simp [CompactJetPolynomial.center] at hx

theorem _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.origin_avoids_center : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.origin d) ∉ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support := by
  change _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.origin d) ∉ ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support : Set (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d))
  rw [_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal_support]
  intro h
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  obtain ⟨z,hz⟩ := hj
  have he : CompactLogJetIdeal.point (d.curveCenters j) z = _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.origin d :=
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).isOpenEmbedding.injective hz
  have hc : CompactLogJetIdeal.point (d.curveCenters j) z =
      CompactJetPolynomial.centerPoint (d.curveCenters j) := by
    apply Set.mem_singleton_iff.mp
    erw [← CompactLogJetIdeal.range_point]
    exact ⟨z,rfl⟩
  exact _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.origin_ne_center d _ (he.symm.trans hc)

theorem _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal_support_ne_top : (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d).support ≠ ⊤ := by
  intro h
  exact _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.origin_avoids_center d (by rw [h]; trivial)

abbrev _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup : Scheme := PiExponentSeshadri.BlowupGluing.scheme (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d)
abbrev _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d ⟶ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d :=
  PiExponentSeshadri.BlowupGluing.projection (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d)
def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d ⟶ Spec (.of ℂ) := _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap d

instance _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection_proper : IsProper (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) := by infer_instance
instance _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap_proper : IsProper (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) := by
  dsimp [_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap]
  infer_instance

def _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A : LineBundle (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d) := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d).pullback (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d)
abbrev _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J : LineBundle (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d) :=
  PiExponentSeshadri.BlowupGluing.exceptionalLineBundle (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d)
abbrev _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exceptionalInclusion : (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d).sheaf ⟶ structureSheaf (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d) :=
  PiExponentSeshadri.BlowupGluing.exceptionalInclusion (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d)

theorem _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exceptional_presents :
    PresentsPullbackIdeal (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exceptionalInclusion d) :=
  PiExponentSeshadri.BlowupGluing.exceptional_presents (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d)

theorem _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.isBlowup : IsBlowup (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) :=
  PiExponentSeshadri.BlowupGluing.isBlowup (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d)

end PiExponent.AdmissibleBlowupGeometry

end

end OAI


