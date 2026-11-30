-- Prove2me | solution 1 for N4Code.Y3WeightCondB_dRow2Le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:54.631569+00:00
-- url     : https://prove2.me/submissions/0129e201-4336-4614-a05c-72d930084367

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_20.hex_1f.Thm_N4Code_w5_eq_w5ArgY3_of_Y3WeightCondB
import Theorems.hex_61.hex_6e.Thm_N4Code_w5ArgY3_eq

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d w3 w5 w6 : ℕ)
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) (h35 : count C 3 ≤ count C 5)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h1 : count C 1 = 1)
    (hw3 : w3 ≤ count C 3) (hw6 : w6 ≤ count C 6) :
    (Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d) ↔
      (w5 = w5ArgY3 C w3 ∧ W3mem C d w3 w6) := by
  constructor
  · intro h
    rcases h with ⟨hY, hless⟩
    have hw5eq : w5 = w5ArgY3 C w3 := w5_eq_w5ArgY3_of_Y3WeightCondB C w3 w5 w6 hpar53 h35 hY
    refine ⟨hw5eq, ?_⟩
    rcases hY with ⟨hsum3, heq3, hdiff3⟩
    have hsum : count C 3 + count C 6 + 1 ≤ 2 * (w3 + w6) := by omega
    have hdiff : 2 * w3 + count C 6 + 1 ≤ 2 * w6 + count C 3 := by omega
    have hth : n + count C 6 + 1 ≤ 2 * w6 + 2 * d := by
      have htot : count C 1 + count C 3 + count C 5 + count C 6 = n := by
        simp [totalCounts] at htotal
        omega
      have hsub_even : Even (count C 5 - count C 3) := (Nat.even_sub h35).2 hpar53
      rcases hsub_even with ⟨k, hk⟩
      have hk2 : count C 5 - count C 3 = 2 * k := by omega
      have hdiv : (count C 5 - count C 3) / 2 = k := by
        rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
      have hless' : 1 + count C 3 + k + count C 6 - w6 ≤ d := by
        have hh : 1 + (count C 3 - w3) + w5 + (count C 6 - w6) ≤ d := hless
        rw [hw5eq] at hh
        unfold w5ArgY3 at hh
        rw [hdiv] at hh
        omega
      have hn : n = 1 + 2 * count C 3 + 2 * k + count C 6 := by omega
      omega
    unfold W3mem
    exact ⟨hsum, hdiff, hth, hw3, hw6⟩
  · intro h
    rcases h with ⟨hw5eq, hW3⟩
    rcases hW3 with ⟨hsum, hdiff, hth, _hw3, _hw6⟩
    refine ⟨?_, ?_⟩
    · unfold Y3WeightCondB
      have heq3 : count C 3 + 2 * w5 = count C 5 + 2 * w3 := by
        rw [hw5eq]
        exact w5ArgY3_eq C w3 hpar53 h35
      have hsum3 : 2 * (w5 + w6) ≥ count C 5 + count C 6 + 1 := by omega
      have hdiff3 : count C 3 + 2 * w6 ≥ count C 6 + 2 * w3 + 1 := by omega
      exact ⟨hsum3, heq3, hdiff3⟩
    · unfold dRow2Le
      have htot : count C 1 + count C 3 + count C 5 + count C 6 = n := by
        simp [totalCounts] at htotal
        omega
      have hsub_even : Even (count C 5 - count C 3) := (Nat.even_sub h35).2 hpar53
      rcases hsub_even with ⟨k, hk⟩
      have hk2 : count C 5 - count C 3 = 2 * k := by omega
      have hdiv : (count C 5 - count C 3) / 2 = k := by
        rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
      have hn : n = 1 + 2 * count C 3 + 2 * k + count C 6 := by omega
      have hle : 1 + count C 3 + k + count C 6 - w6 ≤ d := by omega
      have hh : 1 + (count C 3 - w3) + (w5ArgY3 C w3) + (count C 6 - w6) ≤ d := by
        unfold w5ArgY3
        rw [hdiv]
        omega
      simpa [hw5eq] using hh
end N4Code
