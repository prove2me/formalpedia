-- Prove2me | solution 2 for Scott1980.Neighborhood.exercise_8_25
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:07:40.211301+00:00
-- url     : https://prove2.me/submissions/73038a02-9f84-4a0b-be34-d0d78e3d0905

import Definitions.hex_db.hex_27.Def_Scott1980_Neighborhood_Exercise825Unit
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
import Definitions.hex_85.hex_72.Def_Scott1980_Neighborhood_Exercise825
import Theorems.hex_14.hex_25.Thm_Scott1980_Neighborhood_exercise_8_25_main


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
theorem _root_.solution :
    fixedNbhd (Exercise823.fixOp (tOpMap cCombinator)) ≅ᴰ
      funSpace (fixedNbhd (Exercise823.fixOp (tOpMap cCombinator)))
        (fixedNbhd (Exercise823.fixOp (tOpMap cCombinator))) :=
  exercise_8_25_main
end Scott1980.Neighborhood
