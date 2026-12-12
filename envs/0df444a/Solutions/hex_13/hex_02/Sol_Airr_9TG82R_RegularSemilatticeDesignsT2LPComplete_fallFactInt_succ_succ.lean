-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.fallFactInt_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:16:35.938304+00:00
-- url     : https://prove2.me/submissions/5665652f-f559-4fbb-8660-5dbabb581a37

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (x : Int) :
    ∀ r : Nat, fallFactInt (x + 1) (r + 1) = (x + 1) * fallFactInt x r
  | 0 => by simp [fallFactInt]
  | r + 1 => by
    have ih := solution x r
    change fallFactInt (x + 1) (r + 1) * (x + 1 - ((r + 1 : Nat) : Int)) =
      (x + 1) * (fallFactInt x r * (x - (r : Int)))
    rw [ih]
    have hsub : x + 1 - ((r + 1 : Nat) : Int) = x - (r : Int) := by omega
    rw [hsub]; ac_rfl
