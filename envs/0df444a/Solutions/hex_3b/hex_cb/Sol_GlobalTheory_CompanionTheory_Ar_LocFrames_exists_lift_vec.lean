-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFrames.exists_lift_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:50.869706+00:00
-- url     : https://prove2.me/submissions/7ca30fdf-c476-4e1c-b7eb-b914c70f6d8d

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_e1.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalLieModelExtendsStatement
import Definitions.hex_fc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializesStatement
import Definitions.hex_21.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorComplexPointStatement
import Definitions.hex_1b.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsActionComplexPointStatement
import Definitions.hex_17.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointValueHolomorphic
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFrames
open GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.LieTangent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.CompanionTheory.Ar.LocFrames
theorem _root_.solution (Y : Model Xo c β) {A : Type} [CommRing A] (f : Sp A ⟶ Xo.XF c)
    (t : epsAt (f ≫ Y.j) ⟶ Y.t.G) :
    ∃ vR : epsAt (under f) ⟶ Xo.univ.t.G, ∀ (χ : A →+* ℂ) (v : epsAt (under (spMap χ ≫ f)) ⟶ Xo.univ.t.G)
      (v' : epsAt ((spMap χ ≫ f) ≫ Y.j) ⟶ Y.t.G), v.left = spMap (dualMap χ) ≫ vR.left →
      v'.left = spMap (dualMap χ) ≫ t.left → SameVec Y (spMap χ ≫ f) v v' := by
  have hp : IsPullback Y.m0.toSABMap.φ Y.oF.t.G.hom Xo.univ.t.G.hom (pullback.fst _ _) := Y.m0.cart.1
  have hq : IsPullback Y.m.φ Y.oF.t.G.hom Y.t.G.hom Y.j := Y.m.cart.1
  have ht : t.left ≫ Y.t.G.hom = (spMap (algebraMap A (DualNumber A)) ≫ f) ≫ Y.j := by
    rw [Category.assoc]; exact Over.w t
  let u := hq.lift _ _ ht
  have hu : u ≫ Y.oF.t.G.hom = spMap (algebraMap A (DualNumber A)) ≫ f := hq.lift_snd _ _ ht
  refine ⟨Over.homMk (u ≫ Y.m0.toSABMap.φ) ?_, fun χ v v' hv hv' => ?_⟩
  · change (u ≫ Y.m0.toSABMap.φ) ≫ Xo.univ.t.G.hom = spMap (algebraMap A (DualNumber A)) ≫ f ≫ pullback.fst _ _
    rw [Category.assoc, hp.w, ← Category.assoc, hu, Category.assoc]
  refine ⟨spMap (dualMap χ) ≫ u, ?_, ?_, ?_⟩
  · rw [Category.assoc, hu, ← Category.assoc, ← Category.assoc]
    congr 1
    exact spec_dual_alg χ
  · rw [hv]; simp
  · rw [hv', Category.assoc]
    congr 1
    exact hq.lift_fst _ _ ht
end GlobalTheory.CompanionTheory.Ar.LocFrames
