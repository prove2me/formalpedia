-- Prove2me | solution 1 for Cycbp.S2_of_group
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:02:27.631948+00:00
-- url     : https://prove2.me/submissions/71eb418f-b220-4b73-b10c-7e96387d9444

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound

open Cycbp
open SimpleGraph

/-- The remark after (eq:S2deficit): for `a + c ≤ b − 1`, `b² − a(k−2) − c·k ∈ S_2`. -/
theorem solution {k e a c : ℕ} (hk5 : 5 ≤ k) (hac : a + c ≤ k - 2)
    (he : e + a * (k - 2) + c * k = (k - 1) ^ 2) : S2 k e := by
  refine ⟨k - 1 - a - c, a, c, by omega, ?_, ?_⟩
  · -- e + c = (b − a − c)·b + a, checked over ℤ
    have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by push_cast [show 2 ≤ k by omega]; ring
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
    have hs : ((k - 1 - a - c : ℕ) : ℤ) = (k : ℤ) - 1 - a - c := by
      omega
    have he' : (e : ℤ) + a * ((k : ℤ) - 2) + c * k = ((k : ℤ) - 1) ^ 2 := by
      have := congrArg (fun m : ℕ => (m : ℤ)) he
      push_cast [hk2, hk1] at this
      linarith
    zify [show a + c ≤ k - 1 by omega, show a ≤ k - 1 by omega, show 1 ≤ k by omega] at hs ⊢
    rw [hs]
    linear_combination he'
  · -- e ≥ 1 since a(k−2) + ck ≤ (b−1)(b+1) = b² − 1
    by_contra h0
    have h0' : e = 0 := by omega
    subst h0'
    have h3 : a * (k - 2) + c * k ≤ (k - 2) * k := by
      calc a * (k - 2) + c * k ≤ a * k + c * k := by
            have := Nat.mul_le_mul_left a (show k - 2 ≤ k by omega); omega
        _ = (a + c) * k := by ring
        _ ≤ (k - 2) * k := Nat.mul_le_mul_right _ hac
    have h4 : (k - 2) * k < (k - 1) ^ 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      simp only [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
      nlinarith
    omega
