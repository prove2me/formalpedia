-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.loss_product_abs_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:47:02.507175+00:00
-- url     : https://prove2.me/submissions/ec4bc5d4-292f-4a53-b4fd-a955a4e99e78

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_ec.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_finset_prod_list_prod_comm
import Theorems.hex_68.hex_9e.Thm_Formalism_MainNotions_BridgeLemma_list_prod_le_pow_length_local
import Theorems.hex_f6.hex_9f.Thm_Formalism_MainNotions_BridgeLemma_foldr_max_le_list_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_34.hex_20.Thm_Formalism_HermitianLatticeCounting_P_prodMaxInvLeSq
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Finset
variable {ι : Type}
variable [Fintype ι]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (P : Finset ι) (E : List ℕ) (Dn : ι → ℕ → ℝ) (X B e : ℝ)
    (hB : 1 ≤ B) (he : 0 ≤ e)
    (hD : ∀ l ∈ E, ∀ v, 0 < Dn v l) (hDp : ∀ l ∈ E, 1 ≤ ∏ v, Dn v l)
    (hDX : ∀ l ∈ E, ∏ v, max 1 (Dn v l) ≤ X) :
    ∏ v ∈ P, (B * (E.map (fun l => max 1 (Dn v l)⁻¹)).foldr max 1) ^ e ≤
      (B ^ Fintype.card ι * X ^ E.length) ^ e := by
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hf : ∀ v, (E.map (fun l => max 1 (Dn v l)⁻¹)).foldr max 1 ≤ (E.map (fun l => max 1 (Dn v l)⁻¹)).prod ∧
      1 ≤ (E.map (fun l => max 1 (Dn v l)⁻¹)).prod ∧ 1 ≤ (E.map (fun l => max 1 (Dn v l)⁻¹)).foldr max 1 :=
    fun v => foldr_max_le_list_prod E (fun l => max 1 (Dn v l)⁻¹) (fun l _ => le_max_left _ _)
  have h0 : ∀ v, 0 ≤ B * (E.map (fun l => max 1 (Dn v l)⁻¹)).foldr max 1 :=
    fun v => mul_nonneg hB0 (le_trans zero_le_one (hf v).2.2)
  rw [Real.finsetProd_rpow P _ (fun v _ => h0 v)]
  apply Real.rpow_le_rpow (Finset.prod_nonneg (fun v _ => h0 v)) _ he
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  have e1 : B ^ P.card ≤ B ^ Fintype.card ι := pow_le_pow_right₀ hB (Finset.card_le_univ P)
  have e2 : ∏ v ∈ P, (E.map (fun l => max 1 (Dn v l)⁻¹)).foldr max 1 ≤ X ^ E.length := by
    refine le_trans (Finset.prod_le_prod (fun v _ => le_trans zero_le_one (hf v).2.2) (fun v _ => (hf v).1)) ?_
    rw [finset_prod_list_prod_comm P E (fun v l => max 1 (Dn v l)⁻¹)]
    apply list_prod_le_pow_length_local
    · intro l _
      exact Finset.prod_nonneg (fun v _ => le_trans zero_le_one (le_max_left _ _))
    · intro l hl
      have h := (Formalism.HermitianLatticeCounting.P.prodMaxInvLeSq ι (fun v => Dn v l) P (hD l hl) (hDp l hl)).2
      simp only [one_div] at h
      exact le_trans h (hDX l hl)
  exact mul_le_mul e1 e2 (Finset.prod_nonneg (fun v _ => le_trans zero_le_one (hf v).2.2)) (by positivity)
end Formalism.MainNotions.BridgeLemma
