-- Prove2me | solution 1 for D1Bound5.smallPairSieve_1_1_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:39:06.484521+00:00
-- url     : https://prove2.me/submissions/b68cc762-db7d-4c2d-a811-cb50c8006a18

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions
import Theorems.hex_de.hex_6c.Thm_D1Bound5_coordinateSquareSieveValid_cons
import Theorems.hex_c9.hex_0c.Thm_D1Bound5_coordinateSquareSieveValid_nil
import Theorems.hex_fa.hex_b0.Thm_D1Bound5_smallPairMask_1_1_0_valid
import Theorems.hex_ff.hex_b9.Thm_D1Bound5_smallPairMask_1_1_10_valid
import Theorems.hex_98.hex_b0.Thm_D1Bound5_smallPairMask_1_1_11_valid
import Theorems.hex_69.hex_70.Thm_D1Bound5_smallPairMask_1_1_12_valid
import Theorems.hex_3b.hex_38.Thm_D1Bound5_smallPairMask_1_1_13_valid
import Theorems.hex_77.hex_1e.Thm_D1Bound5_smallPairMask_1_1_14_valid
import Theorems.hex_a2.hex_53.Thm_D1Bound5_smallPairMask_1_1_15_valid
import Theorems.hex_6a.hex_84.Thm_D1Bound5_smallPairMask_1_1_16_valid
import Theorems.hex_ec.hex_5e.Thm_D1Bound5_smallPairMask_1_1_17_valid
import Theorems.hex_7b.hex_d6.Thm_D1Bound5_smallPairMask_1_1_18_valid
import Theorems.hex_cb.hex_1c.Thm_D1Bound5_smallPairMask_1_1_19_valid
import Theorems.hex_d1.hex_35.Thm_D1Bound5_smallPairMask_1_1_1_valid
import Theorems.hex_80.hex_22.Thm_D1Bound5_smallPairMask_1_1_20_valid
import Theorems.hex_72.hex_d6.Thm_D1Bound5_smallPairMask_1_1_21_valid
import Theorems.hex_16.hex_10.Thm_D1Bound5_smallPairMask_1_1_22_valid
import Theorems.hex_e8.hex_84.Thm_D1Bound5_smallPairMask_1_1_23_valid
import Theorems.hex_b2.hex_96.Thm_D1Bound5_smallPairMask_1_1_24_valid
import Theorems.hex_64.hex_b9.Thm_D1Bound5_smallPairMask_1_1_2_valid
import Theorems.hex_af.hex_e9.Thm_D1Bound5_smallPairMask_1_1_3_valid
import Theorems.hex_04.hex_18.Thm_D1Bound5_smallPairMask_1_1_4_valid
import Theorems.hex_df.hex_e7.Thm_D1Bound5_smallPairMask_1_1_5_valid
import Theorems.hex_22.hex_94.Thm_D1Bound5_smallPairMask_1_1_6_valid
import Theorems.hex_5e.hex_6f.Thm_D1Bound5_smallPairMask_1_1_7_valid
import Theorems.hex_bb.hex_36.Thm_D1Bound5_smallPairMask_1_1_8_valid
import Theorems.hex_3e.hex_11.Thm_D1Bound5_smallPairMask_1_1_9_valid

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0














































































theorem _root_.solution : CoordinateSquareSieveValid 1 1 smallPairSieve_1_1 := by
  exact
    coordinateSquareSieveValid_cons smallPairMask_1_1_0_valid (
      coordinateSquareSieveValid_cons smallPairMask_1_1_1_valid (
        coordinateSquareSieveValid_cons smallPairMask_1_1_2_valid (
          coordinateSquareSieveValid_cons smallPairMask_1_1_3_valid (
            coordinateSquareSieveValid_cons smallPairMask_1_1_4_valid (
              coordinateSquareSieveValid_cons smallPairMask_1_1_5_valid (
                coordinateSquareSieveValid_cons smallPairMask_1_1_6_valid (
                  coordinateSquareSieveValid_cons smallPairMask_1_1_7_valid (
                    coordinateSquareSieveValid_cons smallPairMask_1_1_8_valid (
                      coordinateSquareSieveValid_cons smallPairMask_1_1_9_valid (
                        coordinateSquareSieveValid_cons smallPairMask_1_1_10_valid (
                          coordinateSquareSieveValid_cons smallPairMask_1_1_11_valid (
                            coordinateSquareSieveValid_cons smallPairMask_1_1_12_valid (
                              coordinateSquareSieveValid_cons smallPairMask_1_1_13_valid (
                                coordinateSquareSieveValid_cons smallPairMask_1_1_14_valid (
                                  coordinateSquareSieveValid_cons smallPairMask_1_1_15_valid (
                                    coordinateSquareSieveValid_cons smallPairMask_1_1_16_valid (
                                      coordinateSquareSieveValid_cons smallPairMask_1_1_17_valid (
                                        coordinateSquareSieveValid_cons smallPairMask_1_1_18_valid (
                                          coordinateSquareSieveValid_cons smallPairMask_1_1_19_valid (
                                            coordinateSquareSieveValid_cons smallPairMask_1_1_20_valid (
                                              coordinateSquareSieveValid_cons smallPairMask_1_1_21_valid (
                                                coordinateSquareSieveValid_cons smallPairMask_1_1_22_valid (
                                                  coordinateSquareSieveValid_cons smallPairMask_1_1_23_valid (
                                                    coordinateSquareSieveValid_cons smallPairMask_1_1_24_valid (
                                                      coordinateSquareSieveValid_nil 1 1)))))))))))))))))))))))))

end D1Bound5
end
