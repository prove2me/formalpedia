-- Prove2me | solution 1 for D1Bound5.smallPairMask_0_2_7_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:48:57.939449+00:00
-- url     : https://prove2.me/submissions/8ce06085-0f15-44b3-b399-794525527019

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_ab.hex_6a.Def_D1Bound5_CoordinateSquareMaskCheck_Definitions
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_46.hex_9c.Def_D1Bound5_SmallPairSieve_0_2_Definitions
import Theorems.hex_5c.hex_ff.Thm_D1Bound5_coordinateSquareMaskCheck_sound

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0























theorem _root_.solution : CoordinateSquareMaskValid 0 2 18 smallPairMask_0_2_7 := by
  apply coordinateSquareMaskCheck_sound
  decide +kernel
























































end D1Bound5
end
