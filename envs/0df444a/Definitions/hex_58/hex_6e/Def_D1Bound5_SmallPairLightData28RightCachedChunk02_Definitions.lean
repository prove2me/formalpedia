-- Prove2me | Definitions.hex_58.hex_6e.Def_D1Bound5_SmallPairLightData28RightCachedChunk02_Definitions
-- name    : D1Bound5_SmallPairLightData28RightCachedChunk02_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:49:27.256747+00:00
-- url     : https://prove2.me/theorems/586eb432-892a-4ec9-a2d1-34b3826b9980
-- title:
--   Small Pair Light Data28Right Cached Chunk02
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared28.rightCachedChunk02`.
-- source:
--   D1Bound5/SmallPairLightData28RightCachedChunk02.lean, lines 7-129, SHA-256 726e3bf8f8f8a4c790b2187399503dc906c7b61897db8f678307bbb5a677e244. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_9f.hex_95.Def_D1Bound5_Prove2MeTransfer_cachedSlice_e0b1f1367349638af47f
import Definitions.hex_2e.hex_0d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_55179a94b792de886787
import Definitions.hex_2d.hex_b9.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b4a6841a5a7dbb86e1f5
import Definitions.hex_f2.hex_13.Def_D1Bound5_Prove2MeTransfer_cachedSlice_46a7c2a01ee9332cefcd
import Definitions.hex_8a.hex_14.Def_D1Bound5_Prove2MeTransfer_cachedSlice_4bdf859b9263e436f77b
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk02 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_e0b1f1367349638af47f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_55179a94b792de886787 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b4a6841a5a7dbb86e1f5 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_46a7c2a01ee9332cefcd _root_.D1Bound5.Prove2MeTransfer.cachedSlice_4bdf859b9263e436f77b))))

end D1Bound5.PairLightPrepared28
end


