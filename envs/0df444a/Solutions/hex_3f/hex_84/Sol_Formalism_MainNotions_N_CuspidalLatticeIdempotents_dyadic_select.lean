-- Prove2me | solution 1 for Formalism.MainNotions.N.CuspidalLatticeIdempotents.dyadic_select
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:35:20.261975+00:00
-- url     : https://prove2.me/submissions/f875f8a7-f360-4d8d-9399-8d507ff8ecb0

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_01.hex_3f.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropositionOneCentralCount
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_19.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesOverLiterature_RayPrimeCountAllToSquarefree
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Theorems.hex_e3.hex_1d.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_dyadic_count
import Theorems.hex_17.hex_c2.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_geom_half
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CuspidalLatticeIdempotents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open scoped ComplexOrder
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace Formalism.MainNotions.N.CuspidalLatticeIdempotents
theorem _root_.solution (D : D7) (X κ : ℝ) (J : ℕ) (hX : 0 < X) (hκ : 0 < κ)
    (hlow2t : X / 2 ^ J < 2 * (X * κ)) (hA8 : 8 * (X * κ) ≤ (ArithmeticCylinders.admissiblePrimesLE D X : ℝ)) :
    ∃ j ∈ Finset.range J, X / 2 ^ (j + 1) * κ ≤ (ArithmeticCylinders.admissiblePrimesDyadic D (X / 2 ^ (j + 1)) : ℝ) := by
  classical
  have ht0 : 0 < X * κ := mul_pos hX hκ
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  let R := Finset.range (⌊X⌋₊ + 1)
  have hdy := dyadic_count D.ntypes.admissible X J
  have hall : ArithmeticCylinders.admissiblePrimesLE D X = (R.filter (fun p => D.ntypes.admissible p ∧ (p : ℝ) ≤ X)).card := by
    have hm : ∀ p, p ∈ R.filter (fun p => D.ntypes.admissible p ∧ (p : ℝ) ≤ X) ↔
        D.ntypes.admissible p ∧ (p : ℝ) ≤ X := by
      intro p
      simp only [R, Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨Nat.lt_succ_of_le (Nat.le_floor h.2), h⟩
    unfold ArithmeticCylinders.admissiblePrimesLE
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun p => (hm p).symm)), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hlowc : ((R.filter (fun p => D.ntypes.admissible p ∧ (p : ℝ) ≤ X / 2 ^ J)).card : ℝ) ≤ X / 2 ^ J := by
    have hsub : R.filter (fun p => D.ntypes.admissible p ∧ (p : ℝ) ≤ X / 2 ^ J) ⊆ Finset.Icc 1 ⌊X / 2 ^ J⌋₊ := by
      intro p hp
      simp only [R, Finset.mem_filter] at hp
      simp only [Finset.mem_Icc]
      exact ⟨hp.2.1.1.one_lt.le, Nat.le_floor hp.2.2⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc ((R.filter _).card : ℝ) ≤ (⌊X / 2 ^ J⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ X / 2 ^ J := Nat.floor_le (by positivity)
  have hwin : ∀ j, ((R.filter (fun p => D.ntypes.admissible p ∧ X / 2 ^ (j + 1) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ 2 * (X / 2 ^ (j + 1)))).card) = ArithmeticCylinders.admissiblePrimesDyadic D (X / 2 ^ (j + 1)) := by
    intro j
    have h2 : 2 * (X / 2 ^ (j + 1)) ≤ X := by
      rw [pow_succ, ← div_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact div_le_self hX.le (one_le_pow₀ (by norm_num))
    have hm : ∀ p, p ∈ R.filter (fun p => D.ntypes.admissible p ∧ X / 2 ^ (j + 1) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ 2 * (X / 2 ^ (j + 1))) ↔
        D.ntypes.admissible p ∧ X / 2 ^ (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * (X / 2 ^ (j + 1)) := by
      intro p
      simp only [R, Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨Nat.lt_succ_of_le (Nat.le_floor (h.2.2.trans h2)), h⟩
    unfold ArithmeticCylinders.admissiblePrimesDyadic
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun p => (hm p).symm)), Nat.card_eq_fintype_card, Fintype.card_coe]
  by_contra hcon
  push Not at hcon
  have hsum : (∑ j ∈ Finset.range J, ((R.filter (fun p => D.ntypes.admissible p ∧ X / 2 ^ (j + 1) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ 2 * (X / 2 ^ (j + 1)))).card : ℝ)) ≤ X * κ := by
    calc (∑ j ∈ Finset.range J, ((R.filter (fun p => D.ntypes.admissible p ∧ X / 2 ^ (j + 1) ≤ (p : ℝ) ∧
            (p : ℝ) ≤ 2 * (X / 2 ^ (j + 1)))).card : ℝ))
        ≤ ∑ j ∈ Finset.range J, X / 2 ^ (j + 1) * κ := by
          apply Finset.sum_le_sum
          intro j hj
          rw [hwin j]
          exact (hcon j hj).le
      _ = (X - X / 2 ^ J) * κ := by rw [← Finset.sum_mul, geom_half]
      _ ≤ X * κ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : 0 ≤ X / 2 ^ J := by positivity
          linarith
  have hdyR : (ArithmeticCylinders.admissiblePrimesLE D X : ℝ) ≤ ((R.filter (fun p => D.ntypes.admissible p ∧ (p : ℝ) ≤ X / 2 ^ J)).card : ℝ) +
      ∑ j ∈ Finset.range J, ((R.filter (fun p => D.ntypes.admissible p ∧ X / 2 ^ (j + 1) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ 2 * (X / 2 ^ (j + 1)))).card : ℝ) := by
    rw [hall]; exact_mod_cast hdy
  linarith
end Formalism.MainNotions.N.CuspidalLatticeIdempotents
