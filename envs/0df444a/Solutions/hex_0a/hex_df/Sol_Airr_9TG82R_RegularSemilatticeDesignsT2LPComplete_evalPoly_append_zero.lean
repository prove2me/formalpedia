-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_append_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:18:22.247278+00:00
-- url     : https://prove2.me/submissions/51e6358d-8146-488d-b10c-8b6d0d99ef44

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (p : List Int) (x : Int) :
    evalPoly (p ++ [0]) x = evalPoly p x := by
  induction p with
  | nil => simp [evalPoly]
  | cons a p ih => simp only [List.cons_append, evalPoly, ih]
