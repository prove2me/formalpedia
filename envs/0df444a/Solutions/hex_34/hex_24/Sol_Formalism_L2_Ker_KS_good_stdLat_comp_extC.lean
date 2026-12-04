-- Prove2me | solution 1 for Formalism.L2.Ker.KS.good_stdLat_comp_extC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:44:57.282502+00:00
-- url     : https://prove2.me/submissions/ee4f8ba2-0a72-414c-8d99-2b90fbe17d3d

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_67.hex_a4.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexNeZeroOfNsmulMem
import Definitions.hex_b7.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NormLeOneOfRoot
import Definitions.hex_83.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NsmulRelIdxMem
import Definitions.hex_f8.hex_f8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapDet
import Theorems.hex_16.hex_ca.Thm_Formalism_L2_Ker_KS_good_zero
import Theorems.hex_db.hex_ad.Thm_Formalism_L2_Ker_KS_good_add
import Theorems.hex_a9.hex_fe.Thm_Formalism_L2_Ker_KS_mem_std
import Theorems.hex_61.hex_83.Thm_Formalism_L2_Ker_KS_extC_vec
import Theorems.hex_56.hex_af.Thm_Formalism_L2_Ker_KS_vec_natsmul
import Theorems.hex_58.hex_ea.Thm_Formalism_L2_Ker_KS_single_eq
import Theorems.hex_eb.hex_bf.Thm_Formalism_L2_Ker_KS_gaussCoord_embedding_fourfold
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_34.hex_e2.Thm_Formalism_InvariantFactorPaths_G7_LemOne_good_zero
import Theorems.hex_92.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_good_add
import Theorems.hex_d8.hex_74.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_good_zero
import Theorems.hex_f6.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_gen_mem
import Theorems.hex_0e.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_mem_iff
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_49.hex_35.Thm_Formalism_L2_Th1_F_Cm1_mem_iff
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_b1.hex_0f.Thm_PI_KerExtCWork_extC
import Theorems.hex_7e.hex_5b.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_nsmul_relIdx_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions
open Formalism.L2.Th1.H (stdLat pow4 imgLat relIdx IsIsom IsSelfDual dualLat altE)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
namespace Formalism.L2.Ker.KS
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (γ : IsoK D) (hγ : γ.AtP p)
    (u : (Ix D → ℂ) ≃ₗ[ℂ] (Ix D → ℂ))
    (h2 : ¬ p ∣ relIdx (stdLat B.L (Ix D)) (imgLat (u : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ)) B.latA)) :
    ∀ x ∈ stdLat B.L (Ix D), Good p (stdLat B.L (Ix D))
      ((u : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ)) ∘ₗ extC D ((B.γ₀.g.symm.trans γ.g).symm : (Ix D → D.host.K) →ₗ[D.host.K] (Ix D → D.host.K))) x := by
  intro x hx
  rw [← Finset.univ_sum_single x]
  refine Finset.sum_induction _ _ (fun a b => good_add hp.out _ _) (good_zero hp.out _ _) ?_
  intro j _
  have hω : x j ∈ TaylorLogMetric.lamOf D cc δ := (SO.mem_iff B _).1 ((mem_std B.L x).1 hx j)
  obtain ⟨s, hs, hmem⟩ := hγ.2 (Pi.single j 1) (by
    intro w
    by_cases h : w = j
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Pi.single_eq_of_ne h]⟩)
  set y : Fin 4 → D.host.E := fun a => (s : D.host.E) * γ.g.symm (Pi.single j 1) a with hy
  have hy' : y = s • γ.g.symm (Pi.single j 1) := by
    funext a
    rw [hy, Pi.smul_apply, nsmul_eq_mul]
  have e1 : (s : ℂ) • extC D ((B.γ₀.g.symm.trans γ.g).symm : (Ix D → D.host.K) →ₗ[D.host.K] (Ix D → D.host.K)) (Pi.single j (x j))
      = B.gC (x j • emb4 D y) := by
    rw [single_eq, map_smul, map_smul, extC_vec, gaussCoord_embedding_fourfold, hy', map_nsmul, vec_natsmul, smul_comm]
    rfl
  have hz : B.gC (x j • emb4 D y) ∈ B.latA := ⟨x j • emb4 D y, SO.gen_mem hω hmem, rfl⟩
  have hz2 : u (B.gC (x j • emb4 D y)) ∈ imgLat (u : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ)) B.latA := ⟨_, hz, rfl⟩
  have hz3 := PI.UnitaryGroupMassFormula.UnitDetRoot.nsmul_relIdx_mem (stdLat B.L (Ix D)) _ hz2
  refine ⟨relIdx (stdLat B.L (Ix D)) (imgLat (u : (Ix D → ℂ) →ₗ[ℂ] (Ix D → ℂ)) B.latA) * s, ?_, ?_⟩
  · intro h
    rcases hp.out.dvd_mul.1 h with h | h
    · exact h2 h
    · exact hp.out.one_lt.ne' (Nat.dvd_one.1 (hs ▸ Nat.dvd_gcd h dvd_rfl))
  · rw [← e1, map_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul] at hz3
    rw [Nat.cast_mul]
    exact hz3
end Formalism.L2.Ker.KS
