-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.fallFactInt_zero_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:16:19.203276+00:00
-- url     : https://prove2.me/submissions/a015b29d-9515-48a2-b5ab-237deedc4349

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution : ∀ r : Nat, fallFactInt 0 (r + 1) = 0
  | 0 => by simp [fallFactInt]
  | r + 1 => by
    change fallFactInt 0 (r + 1) * (0 - ((r + 1 : Nat) : Int)) = 0
    rw [solution r, Int.zero_mul]
