-- Prove2me | solution 1 for Scott1980.Neighborhood.exercise_8_25
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:26:50.556278+00:00
-- url     : https://prove2.me/submissions/0476ea8f-1b21-433f-a039-3a0c1498c2d1

import Definitions.hex_db.hex_27.Def_Scott1980_Neighborhood_Exercise825Unit
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
import Definitions.hex_85.hex_72.Def_Scott1980_Neighborhood_Exercise825
import Theorems.hex_14.hex_25.Thm_Scott1980_Neighborhood_exercise_8_25_main
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem solution :
    fixedNbhd (Exercise823.fixOp (tOpMap cCombinator)) ≅ᴰ
      funSpace (fixedNbhd (Exercise823.fixOp (tOpMap cCombinator)))
        (fixedNbhd (Exercise823.fixOp (tOpMap cCombinator))) := by
  exact exercise_8_25_main
