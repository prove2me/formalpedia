-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.thetaP_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:02:12.693001+00:00
-- url     : https://prove2.me/submissions/29e9c5f3-b38f-4875-bc18-5b510bef0448

import Definitions.hex_94.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_FormPair
import Definitions.hex_8d.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_ThetaPMem
import Theorems.hex_72.hex_5b.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_elim_sub
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_8a.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_elim_eta
import Theorems.hex_c5.hex_26.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_formC_rel_left
import Theorems.hex_4e.hex_7d.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_formC_rel_right
import Theorems.hex_a7.hex_d7.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_formC_sub_left
import Theorems.hex_d2.hex_88.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_formC_sub_right
import Theorems.hex_69.hex_ac.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_form_pair
import Theorems.hex_a3.hex_f5.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamL_apply
import Theorems.hex_c1.hex_ca.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lam_keep
import Theorems.hex_5f.hex_ed.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lift_e_mem
import Theorems.hex_0d.hex_fa.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lift_rep_mem
import Theorems.hex_dd.hex_8e.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_mem_relC_of_K
import Theorems.hex_95.hex_e5.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_pair_e
import Theorems.hex_fc.hex_fa.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_supp_inl
import Theorems.hex_d2.hex_79.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_supp_inr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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


section
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
namespace Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable (hcj : ∀ x, cj (cj x) = x) (hO : ∀ x ∈ O, cj x ∈ O) (t t' : O)
variable {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O}
include hcj
private theorem thetaP_mk_eq_mk_sum_elim_liftOf (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det)
    (hκ₁ : (Z₁.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = 0)
    (hκ₂ : (Z₂.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = 0) (p : PairSet O cj hO Z₁ Z₂)
    (Y : Ix r → O) :
    thetaP O cj hcj hO t t' hu₁ hu₂ hκ₁ hκ₂ p (Submodule.Quotient.mk Y) =
      Submodule.Quotient.mk (Sum.elim (liftOf O p.1.1.toLinearMap fun j => Y (Sum.inl j))
        (liftOf O p.1.2.toLinearMap fun j => Y (Sum.inr j))) := rfl
private theorem mk_sum_elim_eq_of_sub_mem_headCols (a a' b b' : Fin (r + 1) → O) (ha : a - a' ∈ headCols Z₂)
    (hb : b - b' ∈ headCols (cjT O cj hO Z₂)) :
    (Submodule.Quotient.mk (Sum.elim a b) : DDc O cj (Z₂.map O.subtype) t t') =
      Submodule.Quotient.mk (Sum.elim a' b') := by
  apply (Submodule.Quotient.eq _).mpr
  rw [elim_sub]
  exact mem_relC_of_K O cj hO Z₂ t t' _ _ ha hb
private theorem lamC_eq_of_pairSet_mk_eq (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det)
    (p : PairSet O cj hO Z₁ Z₂) (y y₂ : Fin (r + 1) → O)
    (h : p.1.1 (Submodule.Quotient.mk y) = Submodule.Quotient.mk y₂) :
    lamC (Z₂.map O.subtype) (fun j => ((y₂ j : O) : E)) = lamC (Z₁.map O.subtype) (fun j => ((y j : O) : E)) := by
  have key := lam_keep O hu₁ hu₂ p.1.1.toLinearMap p.2.1.1 y y₂ h
  simpa [lamL_apply] using key
end Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
end
end

set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable (hcj : ∀ x, cj (cj x) = x) (hO : ∀ x ∈ O, cj x ∈ O) (t t' : O)
variable {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O}
include hcj
namespace Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
theorem _root_.solution (ht : cj (t : E) = t) (ht' : cj (t' : E) = t')
    (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det)
    (hκ₁ : (Z₁.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = 0)
    (hκ₂ : (Z₂.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = 0)
    (hG₁ : IsUnit (gramC cj (Z₁.map O.subtype) t t').det)
    (hG₂ : IsUnit (gramC cj (Z₂.map O.subtype) t t').det)
    (p : PairSet O cj hO Z₁ Z₂) :
    thetaP O cj hcj hO t t' hu₁ hu₂ hκ₁ hκ₂ p ∈ ThetaC O cj (Z₁.map O.subtype) (Z₂.map O.subtype) t t' := by
  have hl : ∀ y : Fin (r + 1) → O,
      p.1.1 (Submodule.Quotient.mk (liftOf O p.1.1.symm.toLinearMap y)) = Submodule.Quotient.mk y := by
    intro y
    rw [liftOf_spec]
    exact p.1.1.apply_symm_apply _
  have hr : ∀ y : Fin (r + 1) → O,
      p.1.2 (Submodule.Quotient.mk (liftOf O p.1.2.symm.toLinearMap y)) = Submodule.Quotient.mk y := by
    intro y
    rw [liftOf_spec]
    exact p.1.2.apply_symm_apply _
  have he2 := pair_e O cj hcj hO hu₁ hu₂ hκ₁ hκ₂ p
  refine ⟨?_, ?_, ?_⟩
  · intro Y W Y₂ W₂ hY hW
    rw [thetaP_mk_eq_mk_sum_elim_liftOf] at hY hW
    have hY' := (Submodule.Quotient.eq _).mp hY.symm
    have hW' := (Submodule.Quotient.eq _).mp hW.symm
    have e1 : formC O cj (Z₂.map O.subtype) t t' Y₂ W₂ - formC O cj (Z₁.map O.subtype) t t' Y W =
        formC O cj (Z₂.map O.subtype) t t' (Y₂ - Sum.elim (liftOf O p.1.1.toLinearMap fun j => Y (Sum.inl j))
            (liftOf O p.1.2.toLinearMap fun j => Y (Sum.inr j))) W₂ +
          formC O cj (Z₂.map O.subtype) t t' (Sum.elim (liftOf O p.1.1.toLinearMap fun j => Y (Sum.inl j))
            (liftOf O p.1.2.toLinearMap fun j => Y (Sum.inr j)))
            (W₂ - Sum.elim (liftOf O p.1.1.toLinearMap fun j => W (Sum.inl j))
              (liftOf O p.1.2.toLinearMap fun j => W (Sum.inr j))) +
          (formC O cj (Z₂.map O.subtype) t t'
            (Sum.elim (liftOf O p.1.1.toLinearMap fun j => Y (Sum.inl j))
              (liftOf O p.1.2.toLinearMap fun j => Y (Sum.inr j)))
            (Sum.elim (liftOf O p.1.1.toLinearMap fun j => W (Sum.inl j))
              (liftOf O p.1.2.toLinearMap fun j => W (Sum.inr j))) -
            formC O cj (Z₁.map O.subtype) t t' Y W) := by
      rw [formC_sub_left, formC_sub_right]
      ring
    rw [e1]
    exact O.add_mem (O.add_mem (formC_rel_left O cj _ _ _ hG₂ hO _ _ hY')
      (formC_rel_right O cj hcj _ _ _ ht ht' hG₂ hO _ _ hW'))
      (form_pair O cj hcj hO t t' ht ht' hu₁ hu₂ hκ₁ hκ₂ hG₁ hG₂ p Y W)
  · apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨Y, hY0, rfl⟩, rfl⟩
      simp only [GamC, Set.mem_setOf_eq]
      refine ⟨Sum.elim (Y (Sum.inl (Fin.last r)) • Pi.single (Fin.last r) 1)
        (liftOf O p.1.2.toLinearMap fun j => Y (Sum.inr j)), fun a => ?_, ?_⟩
      · simp [Pi.single_apply, Fin.castSucc_ne_last]
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show thetaP O cj hcj hO t t' hu₁ hu₂ hκ₁ hκ₂ p (Submodule.Quotient.mk Y) = _
          rw [thetaP_mk_eq_mk_sum_elim_liftOf, supp_inl O Y hY0]
          exact mk_sum_elim_eq_of_sub_mem_headCols O cj hcj hO t t' _ _ _ _ (lift_e_mem O (f := p.1.1.toLinearMap) p.2.1.2 _)
            (by rw [sub_self]; exact zero_mem _)
        · simp
        · exact (p.2.2.1 _ _ (liftOf_spec O _ _).symm).symm
    · rintro _ ⟨Y₂, hY0, rfl⟩
      refine ⟨(Submodule.Quotient.mk (Sum.elim (Y₂ (Sum.inl (Fin.last r)) • Pi.single (Fin.last r) 1)
          (liftOf O p.1.2.symm.toLinearMap fun j => Y₂ (Sum.inr j))),
          (((Sum.elim (Y₂ (Sum.inl (Fin.last r)) • Pi.single (Fin.last r) 1)
            (liftOf O p.1.2.symm.toLinearMap fun j => Y₂ (Sum.inr j)) : Ix r → O) (Sum.inl (Fin.last r)) : O) : E),
          lamStarC cj (Z₁.map O.subtype) fun b => (((Sum.elim (Y₂ (Sum.inl (Fin.last r)) • Pi.single (Fin.last r) 1)
            (liftOf O p.1.2.symm.toLinearMap fun j => Y₂ (Sum.inr j)) : Ix r → O) (Sum.inr b) : O) : E)), ?_, ?_⟩
      · simp only [GamC, Set.mem_setOf_eq]
        refine ⟨_, fun a => ?_, rfl⟩
        simp [Pi.single_apply, Fin.castSucc_ne_last]
      · have hY₂ : Y₂ = Sum.elim (Y₂ (Sum.inl (Fin.last r)) • Pi.single (Fin.last r) 1) (fun j => Y₂ (Sum.inr j)) := by
          rw [← supp_inl O Y₂ hY0]
          exact elim_eta O Y₂
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show thetaP O cj hcj hO t t' hu₁ hu₂ hκ₁ hκ₂ p (Submodule.Quotient.mk _) = Submodule.Quotient.mk Y₂
          rw [thetaP_mk_eq_mk_sum_elim_liftOf]
          conv_rhs => rw [hY₂]
          exact mk_sum_elim_eq_of_sub_mem_headCols O cj hcj hO t t' _ _ _ _ (lift_e_mem O (f := p.1.1.toLinearMap) p.2.1.2 _)
            (lift_rep_mem O p.1.2 _ _ (liftOf_spec O _ _))
        · simp
        · exact (p.2.2.1 _ _ (hr _)).symm
  · apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨Y, hY0, rfl⟩, rfl⟩
      simp only [GamC', Set.mem_setOf_eq]
      refine ⟨Sum.elim (liftOf O p.1.1.toLinearMap fun j => Y (Sum.inl j))
        (Y (Sum.inr (Fin.last r)) • Pi.single (Fin.last r) 1), fun a => ?_, ?_⟩
      · simp [Pi.single_apply, Fin.castSucc_ne_last]
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show thetaP O cj hcj hO t t' hu₁ hu₂ hκ₁ hκ₂ p (Submodule.Quotient.mk Y) = _
          rw [thetaP_mk_eq_mk_sum_elim_liftOf, supp_inr O Y hY0]
          exact mk_sum_elim_eq_of_sub_mem_headCols O cj hcj hO t t' _ _ _ _ (by rw [sub_self]; exact zero_mem _)
            (lift_e_mem O (f := p.1.2.toLinearMap) he2 _)
        · exact (lamC_eq_of_pairSet_mk_eq O cj hcj hO hu₁ hu₂ p _ _ (liftOf_spec O _ _).symm).symm
        · simp
    · rintro _ ⟨Y₂, hY0, rfl⟩
      refine ⟨(Submodule.Quotient.mk (Sum.elim (liftOf O p.1.1.symm.toLinearMap fun j => Y₂ (Sum.inl j))
          (Y₂ (Sum.inr (Fin.last r)) • Pi.single (Fin.last r) 1)),
          lamC (Z₁.map O.subtype) fun a => (((Sum.elim (liftOf O p.1.1.symm.toLinearMap fun j => Y₂ (Sum.inl j))
            (Y₂ (Sum.inr (Fin.last r)) • Pi.single (Fin.last r) 1) : Ix r → O) (Sum.inl a) : O) : E),
          (((Sum.elim (liftOf O p.1.1.symm.toLinearMap fun j => Y₂ (Sum.inl j))
            (Y₂ (Sum.inr (Fin.last r)) • Pi.single (Fin.last r) 1) : Ix r → O) (Sum.inr (Fin.last r)) : O) : E)),
          ?_, ?_⟩
      · simp only [GamC', Set.mem_setOf_eq]
        refine ⟨_, fun a => ?_, rfl⟩
        simp [Pi.single_apply, Fin.castSucc_ne_last]
      · have hY₂ : Y₂ = Sum.elim (fun j => Y₂ (Sum.inl j)) (Y₂ (Sum.inr (Fin.last r)) • Pi.single (Fin.last r) 1) := by
          rw [← supp_inr O Y₂ hY0]
          exact elim_eta O Y₂
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show thetaP O cj hcj hO t t' hu₁ hu₂ hκ₁ hκ₂ p (Submodule.Quotient.mk _) = Submodule.Quotient.mk Y₂
          rw [thetaP_mk_eq_mk_sum_elim_liftOf]
          conv_rhs => rw [hY₂]
          exact mk_sum_elim_eq_of_sub_mem_headCols O cj hcj hO t t' _ _ _ _ (lift_rep_mem O p.1.1 _ _ (liftOf_spec O _ _))
            (lift_e_mem O (f := p.1.2.toLinearMap) he2 _)
        · exact (lamC_eq_of_pairSet_mk_eq O cj hcj hO hu₁ hu₂ p _ _ (hl _)).symm
        · simp
end Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
