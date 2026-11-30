-- Prove2me | solution 1 for V7.Stage1E03.check_eq_exact_of_observations
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:23:05.403935+00:00
-- url     : https://prove2.me/submissions/ccfb9e86-f649-47d1-8949-2c1f5ef7c00b

import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics

set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.semanticsPropDecidable
namespace V7.Stage1E03
theorem _root_.solution (oracle : PairOracle d)
    (check : ObservableGuardCheck d)
    (hx : check.xPair = oracle.observe check.xPair.point)
    (hy : check.yPair = oracle.observe check.yPair.point) :
    check = exactGuardCheck check.kind oracle check.xPair.point check.yPair.point := by
  cases check with
  | mk kind xPair yPair =>
      change (⟨kind, xPair, yPair⟩ : ObservableGuardCheck d) =
        ⟨kind, oracle.observe xPair.point, oracle.observe yPair.point⟩
      congr
end V7.Stage1E03
