-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.strip_prime_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:01:04.350677+00:00
-- url     : https://prove2.me/submissions/2b53414e-0139-4b2f-a9d4-761c439ce507

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_4e.hex_f3.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_strongInd

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) (hpk : p ∣ k) :
    ∃ e m, 1 ≤ e ∧ 1 ≤ m ∧ ¬(p ∣ m) ∧ k = p ^ e * m := by
  induction k using strongInd with
  | _ k ih =>
    rcases hpk with ⟨k', rfl⟩
    have hk'1 : 1 ≤ k' := by
      by_cases h0 : k' = 0
      · subst h0; simp at hk
      · omega
    by_cases hpk' : p ∣ k'
    · have hlt : k' < p * k' := by
        have := hp.1
        have := Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) (by omega : 0 < k')
        simpa using this
      rcases ih k' hlt hk'1 hpk' with ⟨e, m, he, hm, hnd, heq⟩
      refine ⟨e + 1, m, by omega, hm, hnd, ?_⟩
      rw [heq, Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.mul_assoc]
    · exact ⟨1, k', Nat.le_refl 1, hk'1, hpk', by simp⟩
