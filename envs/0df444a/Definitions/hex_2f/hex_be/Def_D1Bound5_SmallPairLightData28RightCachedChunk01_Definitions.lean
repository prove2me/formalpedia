-- Prove2me | Definitions.hex_2f.hex_be.Def_D1Bound5_SmallPairLightData28RightCachedChunk01_Definitions
-- name    : D1Bound5_SmallPairLightData28RightCachedChunk01_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:02:30.612068+00:00
-- url     : https://prove2.me/theorems/2fbe10ef-2cc2-4367-9aaf-8af8defa0b86
-- title:
--   Small Pair Light Data28Right Cached Chunk01
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared28.rightCachedChunk01`.
-- source:
--   D1Bound5/SmallPairLightData28RightCachedChunk01.lean, lines 7-129, SHA-256 d98a33750456521709a02ea71b1fcc364dfb8e50074e8d8518d25c0fd0229496. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_92.hex_23.Def_D1Bound5_Prove2MeTransfer_cachedSlice_5c43e212a640aef63863
import Definitions.hex_aa.hex_37.Def_D1Bound5_Prove2MeTransfer_cachedSlice_594d20d04eca9af45fca
import Definitions.hex_9a.hex_d9.Def_D1Bound5_Prove2MeTransfer_cachedSlice_d162197e2bcdd8f8f6c5
import Definitions.hex_4b.hex_39.Def_D1Bound5_Prove2MeTransfer_cachedSlice_f0f68ea37be6d0697253
import Definitions.hex_63.hex_7f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_552a35937de54736323b
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk01 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_5c43e212a640aef63863 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_594d20d04eca9af45fca (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_d162197e2bcdd8f8f6c5 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_f0f68ea37be6d0697253 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_552a35937de54736323b))))

end D1Bound5.PairLightPrepared28
end


