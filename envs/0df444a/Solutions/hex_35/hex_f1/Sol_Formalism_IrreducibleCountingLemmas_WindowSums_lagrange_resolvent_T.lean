-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.lagrange_resolvent_T
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:01:45.96444+00:00
-- url     : https://prove2.me/submissions/ef5c3a96-7dec-41c6-8ddb-021cd8d08dc1

import Definitions.hex_dc.hex_65.Def_Formalism_PadicSubsetSums_CentralIdempotents_WindowSums
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_cd.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_ContractBij
import Definitions.hex_b3.hex_c8.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_ToolsB
import Definitions.hex_b7.hex_cd.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_FactorialValuationBoundsProofFact
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Mathlib
import Definitions.hex_91.hex_d3.Def_Formalism_GaloisIrreducibility_NoSolvableTransitive
import Definitions.hex_3d.hex_b6.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Adjugate
import Definitions.hex_56.hex_35.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Mobius
import Definitions.hex_a9.hex_d3.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Window
import Definitions.hex_7d.hex_7b.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Koszul
import Definitions.hex_1f.hex_ca.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Parabolic
import Definitions.hex_48.hex_55.Def_Formalism_ResultantValuation_BoundedCubic
import Definitions.hex_7d.hex_81.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Laplace
import Definitions.hex_b1.hex_45.Def_Formalism_ResultantValuation_PrimePairDyadicDisjointAlt
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_42.hex_6b.Thm_Formalism_ZetaNonvanishing_LIFTV_lagrangeIdealSg_proof
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8



set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Polynomial
namespace Formalism.IrreducibleCountingLemmas.WindowSums
theorem _root_.solution : LagrangeT := by
  intro l _ D₁ D₂ ρ hd hρ
  have hass : ∀ a ∈ D₁, ∀ b ∈ D₁ ∪ D₂, a ≠ b →
      Associated (((a : ℤ) : ℤ_[l]) - ((b : ℤ) : ℤ_[l])) ((l : ℤ_[l]) ^ (0 + padicValInt l (a - b))) := by
    intro a _ b _ hab
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    set v := padicValInt l (a - b) with hv
    obtain ⟨c, hc⟩ : (l : ℤ) ^ v ∣ a - b := padicValInt_dvd (a - b)
    have hcn : ¬ (l : ℤ) ∣ c := by
      intro ⟨c', hc'⟩
      have : (l : ℤ) ^ (v + 1) ∣ a - b := ⟨c', by rw [hc, hc']; ring⟩
      have h2 := (padicValInt_dvd_iff (p := l) _ (a - b)).mp this
      rcases h2 with h2 | h2
      · exact hne h2
      · omega
    have hu : IsUnit ((c : ℤ) : ℤ_[l]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff]
      exact ((Nat.prime_iff_prime_int.mp (Fact.out : l.Prime)).coprime_iff_not_dvd.mpr hcn).symm
    rw [zero_add, ← Int.cast_sub, hc]
    push_cast
    exact (associated_mul_unit_left _ _ hu)
  have h := Formalism.ZetaNonvanishing.LIFTV.lagrangeIdealSg_proof l ℤ_[l] 0 D₁ D₂ (fun a => ((a : ℤ) : ℤ_[l])) hd hass
  set E := D₁.sup fun a => (∑ b ∈ D₂, (0 + padicValInt l (a - b))) +
    ∑ a' ∈ D₁.erase a, (0 + padicValInt l (a - a')) with hE
  have hle : E ≤ ρ := by
    rw [hE]; apply Finset.sup_le; intro a ha
    simpa using hρ a ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, mul_comm, C_mul]
  exact Ideal.mul_mem_left _ _ h
end Formalism.IrreducibleCountingLemmas.WindowSums
