-- Prove2me | solution 1 for P07_TwentyFourLeaf
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:29:55.064085+00:00
-- url     : https://prove2.me/submissions/85354844-491e-4838-849e-b6681ca154d2

import Definitions.hex_d4.hex_c8.Def_P07_TwentyFourLeafModel

theorem solution : P13B.Statement := by
  refine ⟨by decide, by decide, ?_⟩
  set_option maxRecDepth 20000 in
    set_option maxHeartbeats 10000000 in
      decide

#print axioms solution
