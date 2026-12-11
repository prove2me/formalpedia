-- Prove2me | solution 1 for Airr_9X9R25.pow2_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:29:27.323145+00:00
-- url     : https://prove2.me/submissions/6614f18c-92a2-47a1-a7cc-92a27f1938cc

theorem solution (d : Nat) (hd : 2 ≤ d) : 4 ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have h1 : 4 ≤ 2 ^ k := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    · have hk1 : k = 1 := by omega
      subst hk1
      decide
