-- Prove2me | Definitions.hex_47.hex_2c.Def_D1Bound5_SmallPairLightData21RightCachedChunk02_Definitions
-- name    : D1Bound5_SmallPairLightData21RightCachedChunk02_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:44:48.46198+00:00
-- url     : https://prove2.me/theorems/472c777c-d187-4d5b-9ed6-9934f57a2b8a
-- title:
--   Small Pair Light Data21Right Cached Chunk02
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared21.rightCachedChunk02`.
-- source:
--   D1Bound5/SmallPairLightData21RightCachedChunk02.lean, lines 7-129, SHA-256 87c2e653f843d77c83c9010083c78fbf8e9cb30d88238374814531f53c27a6f1. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_44.hex_0d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7ed658a0ac2b2186566e
import Definitions.hex_7d.hex_f3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_a1c266db39e7f2c0cd4a
import Definitions.hex_dc.hex_0f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ca6dc02b5ae2879d4e81
import Definitions.hex_ed.hex_f7.Def_D1Bound5_Prove2MeTransfer_cachedSlice_bdfcda1215f2f345670b
import Definitions.hex_7e.hex_5c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_655162c57322f940935a
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk02 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7ed658a0ac2b2186566e (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_a1c266db39e7f2c0cd4a (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ca6dc02b5ae2879d4e81 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_bdfcda1215f2f345670b _root_.D1Bound5.Prove2MeTransfer.cachedSlice_655162c57322f940935a))))

end D1Bound5.PairLightPrepared21
end


