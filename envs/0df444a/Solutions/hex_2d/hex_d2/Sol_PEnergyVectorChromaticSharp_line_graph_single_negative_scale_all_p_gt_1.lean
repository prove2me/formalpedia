-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.line_graph_single_negative_scale_all_p_gt_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:25:34.566362+00:00
-- url     : https://prove2.me/submissions/ae28106e-09c7-45e9-a76b-a9ee6441893f

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_53.hex_a3.Thm_PEnergyVectorChromaticSharp_int_pow_nonneg
import Theorems.hex_79.hex_b7.Thm_PEnergyVectorChromaticSharp_sumPow_le_max_pow_mul_sum

open PEnergyVectorChromaticSharp

theorem solution
    (k m g d : Int) (hk : 0 ≤ k) (hm : 0 ≤ m) (hd : 3 ≤ d) (e : Nat) (ss : List Int)
    (hmem : ∀ s ∈ ss, 0 ≤ s ∧ s ≤ k)
    (htr : sumPow 1 ss = g * m) :
    (m ^ e * sumPow (e + 1) ss ≤ k ^ e * (g * m ^ (e + 1))) ∧
    (2 ≤ (d - 1) * (d - 2)) := by
  refine ⟨?_, ?_⟩
  · have h1 := sumPow_le_max_pow_mul_sum k hk e ss hmem
    rw [htr] at h1
    have hme : 0 ≤ m ^ e := int_pow_nonneg m hm e
    have h2 := Int.mul_le_mul_of_nonneg_left h1 hme
    have hrhs : m ^ e * (k ^ e * (g * m)) = k ^ e * (g * m ^ (e + 1)) := by
      rw [Int.pow_succ]; ac_rfl
    rw [hrhs] at h2; exact h2
  · have h1 : 2 * 1 ≤ (d - 1) * (d - 2) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
