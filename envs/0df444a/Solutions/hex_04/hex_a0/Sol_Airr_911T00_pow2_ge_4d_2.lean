-- Prove2me | solution 2 for Airr_911T00.pow2_ge_4d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:46:02.923012+00:00
-- url     : https://prove2.me/submissions/1fd20756-7712-492a-ad98-d502409bdd6e

theorem solution (d : Nat) (hd : 4 ≤ d) : 4 * d ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have h1 : 4 * k ≤ 2 ^ k := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    · have hk3 : k = 3 := by omega
      subst hk3
      decide
