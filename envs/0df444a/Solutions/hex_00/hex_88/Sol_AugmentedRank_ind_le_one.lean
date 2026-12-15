-- Prove2me | solution 1 for AugmentedRank.ind_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:52.814791+00:00
-- url     : https://prove2.me/submissions/342f5ac3-9fc0-4ab5-ae37-d769786e8245

import Mathlib
import Definitions.hex_e6.hex_43.Def_AR_Basic

open Finset
open AugmentedRank
variable {n : ℕ}
theorem solution (e : Finset (Fin n)) (i : Fin n) : ind e i ≤ 1 := by
  unfold ind; split_ifs <;> simp
