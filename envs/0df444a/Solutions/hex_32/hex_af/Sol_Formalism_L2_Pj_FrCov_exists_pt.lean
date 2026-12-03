-- Prove2me | solution 1 for Formalism.L2.Pj.FrCov.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:09:07.056574+00:00
-- url     : https://prove2.me/submissions/aefea403-bb04-4557-aafb-da3d519f5b31

import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_bf.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBCFrameR
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_9e.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrCovA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_51.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcPm_fst
import Theorems.hex_d6.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_bcPm_snd
import Theorems.hex_79.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_combAt_iff
import Theorems.hex_18.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_eigAt_iff
import Theorems.hex_64.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_eig_comb
import Theorems.hex_0b.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_eig_coords
import Theorems.hex_47.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gs_secCP
import Theorems.hex_dd.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_scal_eq_iff
import Theorems.hex_55.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_tvOf_tv
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.FrCov
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l}
variable (hS' : Out.SecBaseChangeAnySt) (hT : Out.SecTwistSt) {R T T' : Type} [CommRing R] [Algebra c.F R] [CommRing T]
  [Algebra c.F T] [CommRing T'] [Algebra c.F T']
variable {y : FrPt Xo c R} {a : R →ₐ[c.F] T} {M M' N : Mx Dw T} {t t' r : T} {z z' : FrPt Xo c T} {w : FrPt Xo c T'}
include hS' hT
namespace Formalism.L2.Pj.FrCov
theorem _root_.solution (y : FrPt Xo c R) (a : R →ₐ[c.F] T) (M : Mx Dw T) (hM : ∀ τ, IsUnit (M τ).det) (t : Tˣ) : ∃ z, Rl y a M t z := by
  let b := bc hS' hT a y
  let n := fun τ i => ∑ j, M τ i j • tvOf (b.tan τ j)
  have tn := fun τ i => isTanAtG_of (t := Xo.univ.t) (x0 := b.x) (tv (n τ i)) (tv_mem _)
  let s : LB.Sec (PPx b.x) := DVR.SecOps.secScale ((fst (Over.mk b.x) Xo.univ.t.G).left.appTop.hom (toΓ T (t : T))) b.s
  have hs : ∀ i, s.f i = scal b.x (t : T) i * b.s.f i := fun _ => rfl
  refine ⟨⟨b.x, b.x_over, fun τ i => (tv (n τ i)).left, tn, fun τ i => (eigAt_iff c (tn τ i) τ).2 ((tvOf_tv (n τ i)).symm ▸
    eig_comb τ _ (fun j => (eigAt_iff c (b.tan τ j) τ).1 (b.eig τ j)) (M τ i)), fun τ w hw he => ?_, s, fun s' => ?_⟩, rfl,
    fun τ i => (combAt_iff _ (b.tan τ) _ (tn τ i)).2 (tvOf_tv _), bcPm a.toRingHom y.x, bcPm_snd _ _, bcPm_fst _ _, fun i p hp => ?_⟩
  · simp only [combAt_iff _ (tn τ) _ hw, tvOf_tv]
    have hs : ∀ d, ∑ i, d i • n τ i = ∑ k, Matrix.vecMul d (M τ) k • tvOf (b.tan τ k) := fun d => by
      simp only [n, Matrix.vecMul, dotProduct, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    obtain ⟨r, hr, hu⟩ := eig_coords b τ _ ((eigAt_iff c hw τ).1 he)
    refine ⟨Matrix.vecMul r (M τ)⁻¹, ?_, fun d hd => ?_⟩
    · exact hr.trans (Eq.symm ((hs _).trans (by rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (hM τ), Matrix.vecMul_one])))
    · rw [← hu _ (hd.trans (hs d)), Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (hM τ), Matrix.vecMul_one]
  · obtain ⟨r, hr, hu⟩ := b.gen s'
    have k : ∀ d : T, (∀ i, s'.f i = scal b.x d i * s.f i) ↔ ∀ i, s'.f i = scal b.x (d * t) i * b.s.f i := fun d => by
      rw [scal_eq_iff, scal_eq_iff]
      refine forall_congr' fun i => forall_congr' fun p => forall_congr' fun hp => ?_
      rw [(scal_eq_iff _ _ _ _).1 hs i p hp, cst_mul, _root_.mul_assoc]
    exact ⟨r * ↑t⁻¹, (k _).2 (by rwa [Units.inv_mul_cancel_right]), fun d hd => (Units.eq_mul_inv_iff_mul_eq t).2 (hu _ ((k d).1 hd))⟩
  · exact ((scal_eq_iff _ _ _ _).1 hs i p hp).trans (congrArg _ ((gs_secCP (cpS a.toRingHom y.x) y.s (𝟙 _) p i hp).trans
      (congrArg (fun q => gs q p _ (y.s.f i)) (Category.id_comp _))))
end Formalism.L2.Pj.FrCov
