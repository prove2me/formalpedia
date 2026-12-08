-- Prove2me | solution 1 for YM202.le_trans_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:27:45.902595+00:00
-- url     : https://prove2.me/submissions/08fd75bd-aa9e-4e39-b621-22d500734235

theorem solution {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih
