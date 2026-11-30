-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.quantumMinor_row_removal_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:16:57.708674+00:00
-- url     : https://prove2.me/submissions/906eb10f-8e3c-4088-bf3e-72155cd2e575

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_24.hex_44.Thm_P2M_Formalism_MainNotions_LatticeVariant_IsConjPl_symm__3b7868206d2b
import Theorems.hex_fa.hex_81.Thm_Formalism_MainNotions_LatticeVariant_exists_conjPl
import Theorems.hex_23.hex_d2.Thm_Formalism_MainNotions_LatticeVariant_ne_of_split
import Theorems.hex_91.hex_8b.Thm_P2M_Formalism_MainNotions_LatticeVariant_IsConjPl_inj__0acdb2878b73
import Theorems.hex_52.hex_e7.Thm_Formalism_MainNotions_LatticeVariant_projA_refl
import Theorems.hex_e8.hex_7b.Thm_Formalism_MainNotions_LatticeVariant_lTensor_projA_comp
import Theorems.hex_06.hex_47.Thm_Formalism_MainNotions_LatticeVariant_proj_PqTw
import Theorems.hex_9d.hex_a1.Thm_Formalism_MainNotions_LatticeVariant_AdmQ_sub
import Theorems.hex_3e.hex_34.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_succ
import Theorems.hex_22.hex_fd.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_zero
import Theorems.hex_4a.hex_bf.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_succ
import Theorems.hex_b2.hex_3c.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b9.hex_88.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_ne_of_split
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_10.hex_81.Thm_Formalism_MainNotions_ExistsIdealDenominator_exists_conjPl
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_zero
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_zero
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X)
variable {Y}
open Classical
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution (hF : FrobEx N) (h12 : AugmentationCompatibility Y) (i : X.Tw) (hi : X.NonzeroIndexPlace i) (M : ℕ) (j : ℕ) (hj : j ∈ Finset.Icc 1 D.R.m) (b : Bool)
    (Q'' : Finset (PlE D.host)) (hQ'' : ConjCl Q'') :
    ∀ (n : ℕ) (Q : Finset (PlE D.host)) (hs : Q'' ⊆ Q), AdmQ Y i Q M → (Q \ Q'').card = n →
    ∃ ops : List (PlE D.host × ℤ × G D.host.E N.Om), 2 * ops.length = n ∧
      (∀ o ∈ ops, o.1 ∈ Q \ Q'' ∧ (o.2.1 = 1 ∨ o.2.1 = -1) ∧ IsFrob (N.plOm.1 o.1) (normV o.1) o.2.2) ∧
      ∀ a : Y.Dat i j b, Disjoint Q (Y.lev i j b a) →
        (projA i hs M).toLinearMap.lTensor (Y.Fm i j b) (Y.thU i j b Q M a) =
          (ops.map fun o => PqTw Y i j b Q'' M o.1
            (o.2.1 • Multiplicative.toAdd (Y.delU i Q'' M o.2.2))).prod (Y.thU i j b Q'' M a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hs hQ hn
  rcases (Q \ Q'').eq_empty_or_nonempty with hem | ⟨P, hP⟩
  · have hQQ : Q = Q'' := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hem) hs
    subst hQQ
    refine ⟨[], ?_, ?_, ?_⟩
    · rw [← hn, hem]; rfl
    · intro o ho; simp at ho
    · intro a _
      rw [projA_refl]
      simp
  · obtain ⟨hPQ, hPQ''⟩ := Finset.mem_sdiff.1 hP
    obtain ⟨Pb, hc⟩ := exists_conjPl P
    have hne : P ≠ Pb := ne_of_split (hQ.1 P hPQ) hc
    have hPbQ : Pb ∈ Q := hQ.2.2.1 P hPQ Pb hc
    have hPbQ'' : Pb ∉ Q'' := fun h => hPQ'' (hQ'' Pb h P (IsConjPl.symm' hc))
    set Q1 := (Q.erase P).erase Pb with hQ1
    have hs2 : Q1 ⊆ Q := (Finset.erase_subset Pb (Q.erase P)).trans (Finset.erase_subset P Q)
    have hs1 : Q'' ⊆ Q1 := by
      intro R hR
      rw [hQ1, Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h => hPbQ'' (h ▸ hR), fun h => hPQ'' (h ▸ hR), hs hR⟩
    have hcQ1 : ConjCl Q1 := by
      intro R hR R' hRR'
      rw [hQ1, Finset.mem_erase, Finset.mem_erase] at hR ⊢
      refine ⟨?_, ?_, hQ.2.2.1 R hR.2.2 R' hRR'⟩
      · rintro rfl
        exact hR.2.1 (IsConjPl.inj' hRR' hc)
      · rintro rfl
        exact hR.1 (IsConjPl.inj' hRR' (IsConjPl.symm' hc))
    have hA1 : AdmQ Y i Q1 M := AdmQ.sub h12 hi hs2 hQ hcQ1
    have hcard : (Q1 \ Q'').card + 2 = n := by
      rw [hQ1, Finset.erase_sdiff_comm, Finset.erase_sdiff_comm, Finset.card_erase_of_mem,
        Finset.card_erase_of_mem hP, hn]
      · have h2 : 2 ≤ n := by
          rw [← hn]
          have : ({P, Pb} : Finset (PlE D.host)) ⊆ Q \ Q'' := by
            intro R hR
            rw [Finset.mem_insert, Finset.mem_singleton] at hR
            rcases hR with rfl | rfl
            · exact hP
            · exact Finset.mem_sdiff.2 ⟨hPbQ, hPbQ''⟩
          calc 2 = ({P, Pb} : Finset (PlE D.host)).card := (Finset.card_pair hne).symm
            _ ≤ _ := Finset.card_le_card this
        omega
      · exact Finset.mem_erase.2 ⟨hne.symm, Finset.mem_sdiff.2 ⟨hPbQ, hPbQ''⟩⟩
    obtain ⟨ops1, hl1, ho1, ha1⟩ := ih (Q1 \ Q'').card (by omega) Q1 hs1 hA1 rfl
    obtain ⟨P0, hP0, sg, hsg, hstep⟩ :=
      ((h12 i hi M).2 j hj b).2 Q hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hQ.2.2.2.2 P hPQ Pb hPbQ hne hc
    obtain ⟨σ, hσ⟩ := hF P0
    refine ⟨(P0, sg, σ) :: ops1, ?_, ?_, ?_⟩
    · rw [List.length_cons]; omega
    · intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · refine ⟨?_, hsg, hσ⟩
        rcases hP0 with rfl | rfl
        · exact hP
        · exact Finset.mem_sdiff.2 ⟨hPbQ, hPbQ''⟩
      · obtain ⟨h1, h2⟩ := ho1 o ho
        exact ⟨Finset.sdiff_subset_sdiff hs2 (Finset.Subset.refl _) h1, h2⟩
    · intro a ha
      have ha' : Disjoint Q1 (Y.lev i j b a) := Finset.disjoint_of_subset_left hs2 ha
      rw [← lTensor_projA_comp Y i j b hs1 hs2 hs M, hstep a ha σ hσ, proj_PqTw, ha1 a ha', map_zsmul,
        (h12 i hi M).1 Q'' Q1 hs1 hcQ1 hQ'' hA1.2.2.2.1 σ, List.map_cons, List.prod_cons]
      rfl
end Formalism.MainNotions.LatticeVariant
