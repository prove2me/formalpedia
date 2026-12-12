-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.evalPoly_trim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:18:55.652345+00:00
-- url     : https://prove2.me/submissions/4692041d-a98f-4126-8dd7-0af076460134

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_5c.hex_8d.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_trimRev

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (p : List Int) (x : Int) :
    evalPoly (polyTrim p) x = evalPoly p x := by
  unfold polyTrim
  rw [evalPoly_trimRev, List.reverse_reverse]
