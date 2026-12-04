-- Prove2me | solution 1 for Formalism.L2.G.Pend.subD_natAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:50:34.412466+00:00
-- url     : https://prove2.me/submissions/16b1e9ac-a79f-4101-bda7-1db014f8215e

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_15.hex_ba.Thm_Formalism_L2_G_Pend_lamB_cD
import Theorems.hex_ba.hex_d7.Thm_Formalism_L2_G_Pend_ySub_tau
import Theorems.hex_a5.hex_08.Thm_Formalism_L2_G_Pend_ringHom_scale
import Theorems.hex_30.hex_44.Thm_Formalism_L2_G_Pend_alg_eq
import Theorems.hex_4b.hex_c0.Thm_Formalism_L2_G_Pend_subD_C
import Theorems.hex_4e.hex_8f.Thm_Formalism_L2_G_Pend_subD_subst_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3a.hex_c6.Thm_Formalism_L2_G_Pend_subD_X
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
set_option maxHeartbeats 1000000
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (A : ∀ v : Fin (X.Pj j).nV, GL (Fin ((X.Pj j).m + 1)) ((X.Pj j).Qq v)) (G : (X.Pj j).Xsp)
    (hO : OddDeg X j G) :
    subD X Kc j ((X.Pj j).natAct A G) = cD X Kc j (algebraMap X.G.Kf Kc (s0 X j A) * s1 X Kc j (glAt X j A)) *
      lamB X Kc j (fun v => (glAt X j A v)⁻¹) (subD X Kc j G) := by
  have h1 : (X.Pj j).natAct A G = s0 X j A • (X.Pj j).subst (fun v s => (X.Pj j).gPos v s ((A v)⁻¹ : GL _ _)) G := rfl
  rw [h1, map_smul, Algebra.smul_def, alg_eq, map_mul, mul_assoc]
  congr 1
  have hC : ∀ a : X.G.Kf, subD X Kc j ((X.Pj j).subst (fun v s => (X.Pj j).gPos v s ((A v)⁻¹ : GL _ _)) (MvPolynomial.C a)) =
      lamB X Kc j (fun v => (glAt X j A v)⁻¹) (subD X Kc j (MvPolynomial.C a)) := by
    intro a
    have h2 : (X.Pj j).subst (fun v s => (X.Pj j).gPos v s ((A v)⁻¹ : GL _ _)) (MvPolynomial.C a) = MvPolynomial.C a := by
      rw [← MvPolynomial.algebraMap_eq]
      exact AlgHom.commutes _ _
    rw [h2, subD_C, lamB_cD]
  have hX : ∀ x, subD X Kc j ((X.Pj j).subst (fun v s => (X.Pj j).gPos v s ((A v)⁻¹ : GL _ _)) (MvPolynomial.X x)) =
      cD X Kc j (if IsOddPos (blkJ X j x).2 then (ec X Kc j (glAt X j A) (blkJ X j x).1 (blkJ X j x).2)⁻¹ else 1) *
        lamB X Kc j (fun v => (glAt X j A v)⁻¹) (subD X Kc j (MvPolynomial.X x)) := by
    intro x
    rw [subD_subst_X, ySub_tau, subD_X, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rfl
  have key := ringHom_scale
    ((subD X Kc j : (X.Pj j).Xsp →+* DA X Kc j).comp
      ((X.Pj j).subst fun v s => (X.Pj j).gPos v s ((A v)⁻¹ : GL _ _) : (X.Pj j).Xsp →+* (X.Pj j).Xsp))
    ((lamB X Kc j fun v => (glAt X j A v)⁻¹ : DA X Kc j →+* DA X Kc j).comp (subD X Kc j : (X.Pj j).Xsp →+* DA X Kc j))
    (fun x => cD X Kc j (if IsOddPos (blkJ X j x).2 then (ec X Kc j (glAt X j A) (blkJ X j x).1 (blkJ X j x).2)⁻¹ else 1))
    (fun a => by simpa only [RingHom.comp_apply, RingHom.coe_coe] using hC a)
    (fun x => by simpa only [RingHom.comp_apply, RingHom.coe_coe] using hX x)
    (cD X Kc j (s1 X Kc j (glAt X j A))) G ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_coe] using key
  · intro m hm
    simp only [← map_pow, ← map_prod]
    congr 1
    rw [← Finset.prod_fiberwise univ (blkJ X j)]
    unfold s1
    refine Finset.prod_congr rfl fun b _ => ?_
    have h2 : ∏ x ∈ univ.filter (fun x => blkJ X j x = b),
        (if IsOddPos (blkJ X j x).2 then (ec X Kc j (glAt X j A) (blkJ X j x).1 (blkJ X j x).2)⁻¹ else 1) ^ m x =
        (if IsOddPos b.2 then (ec X Kc j (glAt X j A) b.1 b.2)⁻¹ else 1) ^
          (∑ x ∈ univ.filter (fun x => blkJ X j x = b), m x) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2]
    rw [h2]
    by_cases hb : IsOddPos b.2
    · rw [if_pos hb, if_pos hb, ← hO m hm b hb, zpow_neg, zpow_natCast, inv_pow]
    · rw [if_neg hb, if_neg hb, one_pow]
end Formalism.L2.G.Pend
