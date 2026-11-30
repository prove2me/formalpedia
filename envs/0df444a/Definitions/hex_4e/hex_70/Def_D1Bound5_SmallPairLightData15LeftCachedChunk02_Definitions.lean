-- Prove2me | Definitions.hex_4e.hex_70.Def_D1Bound5_SmallPairLightData15LeftCachedChunk02_Definitions
-- name    : D1Bound5_SmallPairLightData15LeftCachedChunk02_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:49:48.147758+00:00
-- url     : https://prove2.me/theorems/4e706939-4b43-43e7-ba76-b72d79311375
-- title:
--   Small Pair Light Data15Left Cached Chunk02
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared15.leftCachedChunk02`.
-- source:
--   D1Bound5/SmallPairLightData15LeftCachedChunk02.lean, lines 7-129, SHA-256 0d227ec112b8ff8bd650ac430492be1e719ea80225d200fdcf961f334bd14ecd. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_5e.hex_aa.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7c129cc43131ad11c21f
import Definitions.hex_4f.hex_21.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8e68575e5acd17036cd0
import Definitions.hex_7d.hex_a0.Def_D1Bound5_Prove2MeTransfer_cachedSlice_0e23b37a452566f496c9
import Definitions.hex_c7.hex_9c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_acb6d3cd9cd8b643cff4
import Definitions.hex_32.hex_5a.Def_D1Bound5_Prove2MeTransfer_cachedSlice_9b8e48d448d7715f91c6
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk02 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7c129cc43131ad11c21f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8e68575e5acd17036cd0 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_0e23b37a452566f496c9 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_acb6d3cd9cd8b643cff4 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_9b8e48d448d7715f91c6))))

end D1Bound5.PairLightPrepared15
end


