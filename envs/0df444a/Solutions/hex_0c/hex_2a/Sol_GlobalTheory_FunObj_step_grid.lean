-- Prove2me | solution 1 for GlobalTheory.FunObj.step_grid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:27:00.937372+00:00
-- url     : https://prove2.me/submissions/4950df9e-7179-49ca-b960-af8bd0675615

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_a0.hex_53.Thm_GlobalTheory_FunObj_highestWeight_neg
import Theorems.hex_64.hex_96.Thm_GlobalTheory_FunObj_natW_step
import Theorems.hex_8d.hex_72.Thm_GlobalTheory_FunObj_entries_shift
import Theorems.hex_27.hex_fa.Thm_GlobalTheory_FunObj_isHC_grid
import Theorems.hex_43.hex_8c.Thm_GlobalTheory_FunObj_entries_parD_succ
import Theorems.hex_51.hex_3a.Thm_GlobalTheory_FunObj_parD_below
import Theorems.hex_29.hex_af.Thm_GlobalTheory_FunObj_neg_sub_mem_block
import Theorems.hex_50.hex_4f.Thm_GlobalTheory_FunObj_neg_step
import Theorems.hex_fc.hex_dd.Thm_GlobalTheory_FunObj_rankV_pos
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b8.hex_08.Thm_Formalism_L2_Ker_TorS_neg
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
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
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : ChiGrid.GridData L sc)
variable (sc)
namespace GlobalTheory.FunObj
theorem _root_.solution {i : ℕ} (hi : i + 1 ≤ D.R.m) (τ : D.what₂.Tau) (r : Fin (G.V (.grid (i + 1) D.R.m)).rank) :
    (wt G (.grid (i + 1) D.R.m) τ).natW r = if h : r.1 < (G.V (.grid i D.R.m)).rank then
      (wt G (.grid i D.R.m) τ).natW ⟨r.1, h⟩ + (wt G (.grid (i + 1) D.R.m) τ).natW ⟨(G.V (.grid i D.R.m)).rank - 1, rank_grid_lt G hi⟩ else 0 := by
  have r0 := rank_grid G (i := i) (by omega)
  have r1 := rank_grid G (i := i + 1) hi
  have h0 := isHC_grid D sc.cGap τ (i := i) (by omega) r0
  have h1 := isHC_grid D sc.cGap τ hi r1
  have hA := h0.1.card_entries.trans h0.2.1
  have hA' := h1.1.card_entries.trans h1.2.1
  have hE : ((entries (Node.par D sc.cGap (.grid i D.R.m) τ)).image Neg.neg).card = (G.V (.grid i D.R.m)).rank := by
    rw [card_image_of_injective _ neg_injective, hA]
  have hF : ((entries (Node.par D sc.cGap (.grid (i + 1) D.R.m) τ)).image Neg.neg).card = (G.V (.grid (i + 1) D.R.m)).rank := by
    rw [card_image_of_injective _ neg_injective, hA']
  obtain ⟨sh, hsh⟩ : ∃ sh : ℚ, entries (Node.par D sc.cGap (.grid i D.R.m) τ) =
      (entries ((num D sc.cGap τ).parD i (num D sc.cGap τ).m)).image (· + sh) := ⟨_, entries_shift _ _⟩
  obtain ⟨sh', hsh'⟩ : ∃ sh' : ℚ, entries (Node.par D sc.cGap (.grid (i + 1) D.R.m) τ) =
      (entries ((num D sc.cGap τ).parD (i + 1) (num D sc.cGap τ).m)).image (· + sh') := ⟨_, entries_shift _ _⟩
  have hsucc : entries ((num D sc.cGap τ).parD (i + 1) (num D sc.cGap τ).m) =
      entries ((num D sc.cGap τ).parD i (num D sc.cGap τ).m) ∪
        TPar.block ((num D sc.cGap τ).cen ((num D sc.cGap τ).m - i) : ℚ) (num D sc.cGap τ).s :=
    entries_parD_succ D sc.cGap τ (j := (num D sc.cGap τ).m) hi
  refine natW_step (t := (num D sc.cGap τ).s) ?_ (r0 ▸ rankV_pos D i D.R.m) (sh - sh')
    (-((num D sc.cGap τ).cen ((num D sc.cGap τ).m - i) : ℚ) - sh') hE ?_ ?_ hF _ _ (fun r => ?_) (fun r => ?_) r
  · rw [r0, r1]
    show _ = _ + sLen D
    simp only [rankV]
    ring
  · rw [hsh, hsh', hsucc]
    exact neg_step _ _ _ _ _
  · intro x hx y hy
    rw [hsh] at hx
    obtain ⟨_, hx', rfl⟩ := mem_image.1 hx
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hx'
    have hy2 : -(-y - sh') - sh' ∈ TPar.block (-((num D sc.cGap τ).cen ((num D sc.cGap τ).m - i) : ℚ) - sh') (num D sc.cGap τ).s := by
      rw [show -(-y - sh') - sh' = y by ring]
      exact hy
    have hy' : -y - sh' ∈ (num D sc.cGap τ).blockC ((num D sc.cGap τ).m - i) := neg_sub_mem_block.1 hy2
    have := parD_below D sc.cGap τ hi hx₀ hy'
    show y < -(x₀ + sh) + (sh - sh')
    linarith
  · have e : ((wt G (.grid i D.R.m) τ).w r : ℚ) = -(((wtOf _ (entries (Node.par D sc.cGap (.grid i D.R.m) τ))).w r.rev : ℤ) : ℚ) := by
      show (((-(wtOf _ (entries (Node.par D sc.cGap (.grid i D.R.m) τ))).w r.rev : ℤ)) : ℚ) = _
      push_cast
      rfl
    rw [e, wtOf_cast hA h0.2.2, highestWeight_neg hA hE]
  · have e : ((wt G (.grid (i + 1) D.R.m) τ).w r : ℚ) = -(((wtOf _ (entries (Node.par D sc.cGap (.grid (i + 1) D.R.m) τ))).w r.rev : ℤ) : ℚ) := by
      show (((-(wtOf _ (entries (Node.par D sc.cGap (.grid (i + 1) D.R.m) τ))).w r.rev : ℤ)) : ℚ) = _
      push_cast
      rfl
    rw [e, wtOf_cast hA' h1.2.2, highestWeight_neg hA' hF]
end GlobalTheory.FunObj
