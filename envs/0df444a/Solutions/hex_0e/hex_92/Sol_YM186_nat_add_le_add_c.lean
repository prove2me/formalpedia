-- Prove2me | solution 1 for YM186.nat_add_le_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:08:58.125573+00:00
-- url     : https://prove2.me/submissions/d622530d-dab9-41c7-b252-d97c785670cd

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)
