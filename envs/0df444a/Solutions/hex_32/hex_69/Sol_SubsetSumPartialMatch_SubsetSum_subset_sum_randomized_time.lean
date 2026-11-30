-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.subset_sum_randomized_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:22:57.468032+00:00
-- url     : https://prove2.me/submissions/ac714a8c-e3e4-4066-9ac8-53976a48220a

import Theorems.hex_64.hex_65.Thm_SubsetSumPartialMatch_SubsetSum_reduction_to_partial_match
import Theorems.hex_a9.hex_dd.Thm_SubsetSumPartialMatch_SubsetSum_circuits_give_admissible
import Theorems.hex_2b.hex_6b.Thm_SubsetSumPartialMatch_SubsetSum_volume_envelope_exponent_pair
import Theorems.hex_6e.hex_57.Thm_SubsetSumPartialMatch_SubsetSum_section4_parameters

open SubsetSumPartialMatch.SubsetSum

/-- Running-time bounds are monotone in the exponent. -/
theorem solves_mono {e e' : ℝ} (h : SolvesSubsetSumIn e) (hee : e ≤ e') :
    SolvesSubsetSumIn e' := by
  obtain ⟨P, h1, h2, h3⟩ := h
  refine ⟨P, h1, h2, fun B hB => ?_⟩
  obtain ⟨C, N, hC, hb⟩ := h3 B hB
  refine ⟨C, N, hC, fun n hn z τ hL ω => ?_⟩
  obtain ⟨t, ht, hc⟩ := hb n hn z τ hL ω
  refine ⟨t, ht, hc.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hee (Nat.cast_nonneg n))) hC.le

theorem solution : SolvesSubsetSumIn (1 / 2 - 1 / 450000) := by
  obtain ⟨a, b, l, r, ha, hab, hb, hκ, hline, hlr⟩ := section4_parameters
  have hK : (l, r) ∈ K (1 / 2) := (volume_envelope_exponent_pair ha hab hb hκ).2 l r hline
  have hadm : AdmissiblePair l r := circuits_give_admissible hK
  set ξ : ℝ := 1 / 4 - (l + r) / 2 with hξdef
  have hξ : 0 < ξ := by rw [hξdef]; linarith
  have hlrξ : l + r ≤ 1 / 2 - 2 * ξ := by rw [hξdef]; linarith
  have hε : 0 < ξ / 9 - 1 / 450000 := by rw [hξdef]; linarith
  have := reduction_to_partial_match hadm hξ hlrξ hε
  refine solves_mono this ?_
  linarith
