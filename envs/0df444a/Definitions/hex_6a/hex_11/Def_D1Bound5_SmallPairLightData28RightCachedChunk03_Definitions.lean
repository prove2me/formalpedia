-- Prove2me | Definitions.hex_6a.hex_11.Def_D1Bound5_SmallPairLightData28RightCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData28RightCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:41:39.668993+00:00
-- url     : https://prove2.me/theorems/6a110029-97e6-4b00-a964-d70d1886cd02
-- title:
--   Small Pair Light Data28Right Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared28.rightCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData28RightCachedChunk03.lean, lines 7-129, SHA-256 72791cf34cbb0f6437c1438d6ffede0c890d56b29d0daadca7621d9f6f447fa3. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_b5.hex_32.Def_D1Bound5_Prove2MeTransfer_cachedSlice_11fd219632bd42b3ebe4
import Definitions.hex_60.hex_82.Def_D1Bound5_Prove2MeTransfer_cachedSlice_0faf14afc108a3e9fab7
import Definitions.hex_37.hex_ba.Def_D1Bound5_Prove2MeTransfer_cachedSlice_638a524b82b02535c710
import Definitions.hex_1f.hex_d3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3c8eaadc64721e271091
import Definitions.hex_c1.hex_e1.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c91e9d559227b71aa4bb
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_11fd219632bd42b3ebe4 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_0faf14afc108a3e9fab7 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_638a524b82b02535c710 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3c8eaadc64721e271091 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c91e9d559227b71aa4bb))))

end D1Bound5.PairLightPrepared28
end


