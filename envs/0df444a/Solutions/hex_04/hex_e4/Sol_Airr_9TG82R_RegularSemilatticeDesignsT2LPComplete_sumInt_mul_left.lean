-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.sumInt_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:15:51.036272+00:00
-- url     : https://prove2.me/submissions/9eafae44-7e79-4626-b87c-81813284fc00

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (n : Nat) (c : Int) (f : Nat → Int) :
    c * sumInt n f = sumInt n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, Int.mul_add, ih]
