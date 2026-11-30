-- Prove2me | solution 1 for O3.stage9Execution_theta_denominators_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:01.945467+00:00
-- url     : https://prove2.me/submissions/9e736de3-3d32-4aa6-b70d-76f0fc55d0b8

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Theorems.hex_c8.hex_41.Thm_O3_stage9Theta_pos
import Theorems.hex_17.hex_bd.Thm_O3_stage9_two_mul_theta_sub_one_pos


set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution {d : ℕ} (n i : ℕ)
    (oracle : PairOracle d) (M : ℝ) (U : Vec d) :
    0 < (stage9ExecutionConfig n oracle M U).theta i ∧
      0 < 2 * (stage9ExecutionConfig n oracle M U).theta i - 1 := by
  exact ⟨stage9Theta_pos n i, stage9_two_mul_theta_sub_one_pos n i⟩
end O3
