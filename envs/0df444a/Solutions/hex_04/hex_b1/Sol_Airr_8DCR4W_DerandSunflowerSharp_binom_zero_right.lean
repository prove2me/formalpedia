-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.binom_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:02:10.55798+00:00
-- url     : https://prove2.me/submissions/91627da2-6019-47b1-9078-5fdad14fe65e

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution : ∀ n : Nat, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl
