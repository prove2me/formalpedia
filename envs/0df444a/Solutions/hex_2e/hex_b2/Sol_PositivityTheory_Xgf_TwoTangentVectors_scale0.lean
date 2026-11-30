-- Prove2me | solution 1 for PositivityTheory.Xgf.TwoTangentVectors.scale0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:47:19.762061+00:00
-- url     : https://prove2.me/submissions/e5843f58-4b15-4b3d-926c-a3db18fb9af2

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Theorems.hex_09.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)
omit [GrpObj G]
namespace PositivityTheory.Xgf.TwoTangentVectors
theorem _root_.solution [GrpObj G] {v : epsAt x ⟶ G} (hv : IsTanAt G x v) : LieTangent.epsScale x 0 ≫ v = 1 := by
  let pr : epsAt x ⟶ Over.mk x := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)))) rfl
  have e : LieTangent.epsScale x 0 = pr ≫ LieTangent.epsZero x := Over.OverMorphism.ext (by
    show Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.epsMul 0)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
    rw [LieTangent.spec_comp]
    congr 2
    ext a <;> simp [GlobalTheory.CompanionTheory.Ar.epsMul, TrivSqZeroExt.algebraMap_eq_inl])
  rw [e, Category.assoc, (LieTangent.isTanAt_iff _).1 hv, MonObj.comp_one]
end PositivityTheory.Xgf.TwoTangentVectors
