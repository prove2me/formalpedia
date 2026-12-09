-- Prove2me | solution 1 for YM180.lt_sub_of_add_lt_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:41:04.021476+00:00
-- url     : https://prove2.me/submissions/4a4bfc3e-ac93-4ba4-9d71-617a91d2ef34

theorem solution {a b c : Nat} (h : a + c < b) : a < b - c := by
  induction c generalizing b with
  | zero =>
    rw [Nat.add_zero] at h
    rw [Nat.sub_zero]
    exact h
  | succ k ih =>
    cases b with
    | zero =>
      rw [Nat.add_succ] at h
      cases h
    | succ b' =>
      rw [Nat.add_succ] at h
      rw [Nat.succ_sub_succ]
      exact ih (Nat.lt_of_succ_lt_succ h)
