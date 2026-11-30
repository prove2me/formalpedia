-- Prove2me | solution 1 for V7.Stage1E03.terminalCheck_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:08.93979+00:00
-- url     : https://prove2.me/submissions/e009fd63-ac92-4635-8b25-46d0cb7a1682

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger

set_option autoImplicit true
open V7
open V7.Stage1E03
namespace V7.Stage1E03
theorem _root_.solution (oracle : PairOracle d) (x y : Point d) :
    terminalCheck (oracle.observe x) (oracle.observe y) =
      exactGuardCheck .terminalDescent oracle x y := rfl
end V7.Stage1E03
