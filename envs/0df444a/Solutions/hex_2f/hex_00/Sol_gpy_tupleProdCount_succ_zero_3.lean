-- Prove2me | solution 3 for gpy_tupleProdCount_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:16.0006+00:00
-- url     : https://prove2.me/submissions/7cfca996-7d2a-4d42-ad38-820881985ec0

import Mathlib
open Classical
theorem solution (k : ℕ) : ((Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc 1 (0))).filter (fun t => ∏ i, t i = (0))).card = 0 := by
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp)
  | (dsimp; try rfl; try simp)
  | ring
  | omega
  | grind
  | aesop
