-- Prove2me | solution 1 for MajorityDepthThree.Exact.count_le_partition_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:41:54.780549+00:00
-- url     : https://prove2.me/submissions/f50e61bf-48e4-46f3-af77-06d5daea1f89

import Definitions.hex_12.hex_08.Def_MajorityDepthThree_Exact_Restrictions
import Definitions.hex_b4.hex_cd.Def_MajorityDepthThree_Exact_Circuits

set_option autoImplicit false

open MajorityDepthThree.Exact

theorem solution {α : Type} [DecidableEq α] (V : Finset α)
    (F : CNF α) (t : ℕ) (hv : ValidCNF V F) (ht : Threshold V F t)
    (R : ℝ) (hR : 0 < R) :
    (theta V F t : ℝ) ≤ R ^ (-(t : ℤ)) * partitionSum V F R := by
  classical
  have hsub : layer V F t ⊆ minimalSets V F := by
    intro S hS
    simp only [layer, Finset.mem_filter] at hS
    simp only [minimalSets, Finset.mem_filter]
    refine ⟨hS.1, fun U hU hUS => ?_⟩
    exact Finset.eq_of_subset_of_card_le hUS (by rw [hS.2]; exact ht U hU)
  have h1 : (theta V F t : ℝ) * R ^ t ≤ partitionSum V F R := by
    unfold partitionSum theta
    calc ((layer V F t).card : ℝ) * R ^ t = ∑ U ∈ layer V F t, R ^ U.card := by
          rw [Finset.sum_congr rfl (g := fun _ => R ^ t)]
          · simp
          · intro U hU
            simp only [layer, Finset.mem_filter] at hU
            rw [hU.2]
      _ ≤ ∑ U ∈ minimalSets V F, R ^ U.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hRt : 0 < R ^ t := by positivity
  rw [zpow_neg, zpow_natCast]
  rw [← div_eq_inv_mul, le_div_iff₀ hRt]
  exact h1
