-- Prove2me | solution 1 for D1Bound5.smallPairMask_1_2_6_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:54:19.826986+00:00
-- url     : https://prove2.me/submissions/48a562d6-553d-4717-8ae3-50b3da082b4d

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_ab.hex_6a.Def_D1Bound5_CoordinateSquareMaskCheck_Definitions
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_7b.hex_e7.Def_D1Bound5_SmallPairSieve_1_2_Definitions
import Theorems.hex_5c.hex_ff.Thm_D1Bound5_coordinateSquareMaskCheck_sound

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0




















theorem _root_.solution : CoordinateSquareMaskValid 1 2 16 smallPairMask_1_2_6 := by
  apply coordinateSquareMaskCheck_sound
  decide +kernel



























































end D1Bound5
end
