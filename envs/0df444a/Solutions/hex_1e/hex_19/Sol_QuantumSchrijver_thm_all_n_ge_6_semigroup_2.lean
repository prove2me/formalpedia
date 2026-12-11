-- Prove2me | solution 2 for QuantumSchrijver.thm_all_n_ge_6_semigroup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:47:19.886883+00:00
-- url     : https://prove2.me/submissions/413f6d41-993c-4bfe-a796-38724275cf3d

import Mathlib
theorem solution : ∀ n : Nat, 6 ≤ n →
    ∃ a b c d : Nat, 4 * a + 6 * b + 7 * c + 9 * d = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n < 10
    · interval_cases n
      · exact ⟨0,1,0,0,by norm_num⟩
      · exact ⟨0,0,1,0,by norm_num⟩
      · exact ⟨2,0,0,0,by norm_num⟩
      · exact ⟨0,0,0,1,by norm_num⟩
    · obtain ⟨a,b,c,d,e⟩ := ih (n-4) (by omega) (by omega)
      exact ⟨a+1,b,c,d,by omega⟩
