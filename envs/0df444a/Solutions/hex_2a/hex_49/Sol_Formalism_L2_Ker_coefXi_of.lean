-- Prove2me | solution 1 for Formalism.L2.Ker.coefXi_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:30:50.39542+00:00
-- url     : https://prove2.me/submissions/0924018b-a116-4d90-b45c-21d08c7bdb95

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_e9.hex_8d.Thm_Formalism_L2_Ker_lx_coeff_coefLast
import Theorems.hex_87.hex_ab.Thm_Formalism_L2_Ker_lx_coefLast_raise
import Theorems.hex_0d.hex_a7.Thm_Formalism_L2_Ker_lx_low_mul
import Theorems.hex_a5.hex_dc.Thm_Formalism_L2_Ker_lx_coeff_low
import Theorems.hex_1c.hex_a8.Thm_Formalism_L2_Ker_lx_low_of
import Theorems.hex_16.hex_ac.Thm_Formalism_L2_Ker_weight_monomial_shift_eq_omega
import Theorems.hex_17.hex_03.Thm_Formalism_L2_Ker_lx_blockEmb_rename
import Theorems.hex_eb.hex_03.Thm_Formalism_L2_Ker_lx_rename_zmon
import Theorems.hex_48.hex_7f.Thm_Formalism_L2_Ker_lx_rename_emb
import Theorems.hex_b0.hex_27.Thm_Formalism_L2_Ker_lx_zExp_prod
import Theorems.hex_05.hex_f9.Thm_Formalism_L2_Ker_prod_rename_weightedHomogeneous_zero
import Theorems.hex_b5.hex_9d.Thm_Formalism_BranchingDeterminantCap_bmLift_xi
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_75.hex_aa.Thm_Formalism_FrobeniusOrbits_ThickExists_coeff_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
variable (lam : ι → DomWeight N) (sg : ι → DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution (hI : InterlaceAll hN lam sg) (hS : SameShiftAll lam sg) : CoefXi hN lam sg K := by
  classical
  unfold CoefXi
  have hIL : ∀ τ, Formalism.BranchingDeterminantCap.bmIL (lamN hN (lam τ)) (sg τ).natW := fun τ => lx_il hN (lam τ) (sg τ) (hI τ) (hS τ)
  have hb : ∀ τ s, bExp hN lam sg τ s = lamN hN (lam τ) s - (sg τ).natW s :=
    fun τ s => lx_expB hN (lam τ) (sg τ) (hI τ) (hS τ) s
  let Z : ι → MvPolynomial (Fin (n + 1) × Fin n) K :=
    fun τ => Formalism.BranchingDeterminantCap.zmon K n (fun s => lamN hN (lam τ) s - (sg τ).natW s)
  let E : ι → MvPolynomial (Fin (n + 1) × Fin n) K := fun τ => Formalism.BranchingDeterminantCap.emb K n (extremal K n (sg τ))
  let G : ι → MvPolynomial (Fin (n + 1) × Fin n) K := fun τ => Formalism.BranchingDeterminantCap.xiB K (lamN hN (lam τ)) (sg τ).natW
  let A : ι → Pol K ι N := fun τ => rename (lxR hN τ) (Z τ * E τ)
  let L : ι → Pol K ι N := fun τ => rename (lxR hN τ) (G τ - Z τ * E τ)
  have hlow : ∀ τ, LxLow hN τ (Formalism.BranchingDeterminantCap.omg fun s => ((bExp hN lam sg τ s : ℕ) : ℤ)) (L τ) := by
    intro τ
    have h := (Formalism.BranchingDeterminantCap.bmLift_xi (R := K) (lamN hN (lam τ)) (sg τ).natW (hIL τ)).2.2
    have e : Formalism.BranchingDeterminantCap.omg (fun s => ((bExp hN lam sg τ s : ℕ) : ℤ)) =
        Formalism.BranchingDeterminantCap.omg (fun s => (((lamN hN (lam τ) s - (sg τ).natW s : ℕ)) : ℤ)) := by
      congr 1
      funext s
      rw [hb]
    rw [e]
    exact lx_low_of hN τ _ _ h
  have hsplit : ∀ τ, Formalism.GradedWeylDivisibility.blockEmb K τ (xiBr K hN (lam τ) (sg τ)) = A τ + L τ := by
    intro τ
    rw [← lx_xi_rename hN (lam τ) (sg τ) (hI τ) (hS τ), lx_blockEmb_rename]
    simp only [A, L, map_sub]
    ring
  have hxi : xiTen hN K lam sg = ∏ τ, (A τ + L τ) := by
    unfold xiTen ten
    exact Finset.prod_congr rfl fun τ _ => hsplit τ
  have hA : ∏ τ, A τ = monomial (zExp hN (bExp hN lam sg)) (1 : K) * upperParabolic hN (hTen K sg) := by
    simp only [A, Z, E, map_mul, Finset.prod_mul_distrib, lx_rename_zmon, lx_rename_emb]
    rw [lx_zExp_prod]
    congr 1
    · refine Finset.prod_congr rfl fun τ _ => Finset.prod_congr rfl fun s _ => ?_
      rw [hb]
    · unfold hTen ten
      rw [map_prod]
  rw [hxi, Finset.prod_add, map_sum, Finset.sum_eq_single Finset.univ]
  · rw [Finset.sdiff_self, Finset.prod_empty, mul_one, hA, lx_coefLast_raise]
  · intro t _ ht
    obtain ⟨τ0, hτ0⟩ : ∃ τ0, τ0 ∉ t := by
      by_contra h
      push Not at h
      exact ht (Finset.eq_univ_of_forall h)
    ext m'
    rw [lx_coeff_coefLast, coeff_zero]
    refine lx_coeff_low hN (τ := τ0) ?_ _ (weight_monomial_shift_eq_omega hN (bExp hN lam sg) τ0 m')
    have hmem : τ0 ∈ Finset.univ \ t := by simp [hτ0]
    rw [← Finset.mul_prod_erase _ _ hmem, mul_left_comm]
    refine lx_low_mul hN (hlow τ0) ?_
    have h1 := prod_rename_weightedHomogeneous_zero hN τ0 t hτ0 (fun τ => Z τ * E τ)
    have h2 := prod_rename_weightedHomogeneous_zero hN τ0 ((Finset.univ \ t).erase τ0) (by simp) (fun τ => G τ - Z τ * E τ)
    have h3 := h1.mul h2
    rw [zero_add] at h3
    exact h3
  · intro h
    exact absurd (Finset.mem_powerset.2 (Finset.Subset.refl _)) h
end Formalism.L2.Ker
