-- Prove2me | solution 2 for RectangularKroneckerSharp.monoid_zero_holes_above_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:01:01.323889+00:00
-- url     : https://prove2.me/submissions/0ff4a835-3413-4632-8a00-6860f753c846

theorem solution (S : Nat → Prop) (d : Nat) (hd : d ≥ 1)
    (hadd : ∀ a b, S a → S b → S (a + b))
    (hwin : ∀ r, d ≤ r → r < 2 * d → S r) :
    ∀ n, d ≤ n → S n := by
  intro n
  refine Nat.strongRecOn (motive := fun k => d ≤ k → S k) n ?_
  intro k ih hk
  by_cases hlt : k < 2 * d
  · exact hwin k hk hlt
  · have hsub_ge : d ≤ k - d := by omega
    have hsub_lt : k - d < k := by omega
    have hprev : S (k - d) := ih (k - d) hsub_lt hsub_ge
    have hbase : S d := hwin d (Nat.le_refl d) (by omega)
    have hsum : (k - d) + d = k := by omega
    rw [← hsum]
    exact hadd (k - d) d hprev hbase
