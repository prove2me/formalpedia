-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared24.left_prefix_000_direct_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:33.004728+00:00
-- url     : https://prove2.me/submissions/a821467b-531a-49be-9dc2-f727c79489c8

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_99.hex_26.Def_D1Bound5_SmallPairLightData24LeftCached_Definitions
import Definitions.hex_f5.hex_d4.Def_D1Bound5_SmallPairLightData24LeftRows_Definitions
import Definitions.hex_3a.hex_4d.Def_D1Bound5_SmallPairLightData24Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 101
      (PairLightPrepared24.leftCached.drop 0) (PairLightPrepared24.leftRows.drop 0) = true := by
  first | rfl | decide
