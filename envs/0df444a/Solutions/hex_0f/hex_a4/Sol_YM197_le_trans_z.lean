-- Prove2me | solution 1 for YM197.le_trans_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:55:17.868467+00:00
-- url     : https://prove2.me/submissions/7beef04f-4e6a-4c11-b0bc-7db5618468b5

theorem solution {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c :=
  match h2 with
  | Nat.le.refl => h1
  | Nat.le.step h => Nat.le.step (solution h1 h)
