-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.falling_variation_domination
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:42:00.722897+00:00
-- url     : https://prove2.me/submissions/1251d42f-ce0b-4cb1-b204-e32be7cd49d1

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
import Theorems.hex_93.hex_c4.Thm_HardyCarlemanHilbertOpial_rising_variation_domination
import Theorems.hex_c9.hex_73.Thm_HardyCarlemanHilbertOpial_sum1_reverse

open HardyCarlemanHilbertOpial

theorem solution (y : Nat → Int) (N : Nat) (hyN : y N = 0) :
    sum1 (fun k => (y (k - 1) + y k) * negInc y k) N ≤ (sum1 (negInc y) N) ^ 2 := by
  let z : Nat → Int := fun k => y (N - k)
  have hz0 : z 0 = 0 := by simp [z, hyN]
  have hrev := rising_variation_domination z hz0 N
  have hterm_eq : ∀ k, 1 ≤ k → k ≤ N →
      posInc z (N + 1 - k) = negInc y k ∧
      (z (N + 1 - k - 1) + z (N + 1 - k)) * posInc z (N + 1 - k)
        = (y (k - 1) + y k) * negInc y k := by
    intro k hk1 hkN
    have hi1 : N - (N + 1 - k) = k - 1 := by omega
    have hi2 : N - (N + 1 - k - 1) = k := by omega
    have hp : posInc z (N + 1 - k) = if y k ≤ y (k - 1) then y (k - 1) - y k else 0 := by
      unfold posInc; simp only [z, hi1, hi2]
    have hpeq : posInc z (N + 1 - k) = negInc y k := by
      rw [hp]; unfold negInc
      by_cases h1 : y k < y (k - 1)
      · have h2 : y k ≤ y (k - 1) := by omega
        simp [h1, h2]
      · by_cases h2 : y k ≤ y (k - 1)
        · simp [h1, h2]; omega
        · simp [h1, h2]
    refine ⟨hpeq, ?_⟩
    rw [hpeq]
    simp only [z, hi1, hi2]
    grind
  have h1 : sum1 (posInc z) N = sum1 (negInc y) N :=
    sum1_reverse (negInc y) (posInc z) N (fun k hk1 hkN => (hterm_eq k hk1 hkN).1)
  have h2 : sum1 (fun k => (z (k - 1) + z k) * posInc z k) N
      = sum1 (fun k => (y (k - 1) + y k) * negInc y k) N :=
    sum1_reverse (fun k => (y (k - 1) + y k) * negInc y k)
      (fun k => (z (k - 1) + z k) * posInc z k) N (fun k hk1 hkN => (hterm_eq k hk1 hkN).2)
  rw [← h1, ← h2]; exact hrev
