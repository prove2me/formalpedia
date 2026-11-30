-- Prove2me | Definitions.hex_4b.hex_11.Def_D1Bound5_SmallPairLightData14RightCachedChunk01_Definitions
-- name    : D1Bound5_SmallPairLightData14RightCachedChunk01_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:46:30.555758+00:00
-- url     : https://prove2.me/theorems/4b119094-2954-442f-a9cf-68bc741114a1
-- title:
--   Small Pair Light Data14Right Cached Chunk01
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared14.rightCachedChunk01`.
-- source:
--   D1Bound5/SmallPairLightData14RightCachedChunk01.lean, lines 7-129, SHA-256 549fd1f34d8aff86c76c1b59a8c94987f29baab2cf7f34b8b88591ca12f628d8. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_13.hex_04.Def_D1Bound5_Prove2MeTransfer_cachedSlice_21b12827d70018bdc702
import Definitions.hex_70.hex_87.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b8998931418a572899f0
import Definitions.hex_af.hex_0f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ae60312a98d7037499da
import Definitions.hex_c1.hex_bd.Def_D1Bound5_Prove2MeTransfer_cachedSlice_36ef8e5ef34290418048
import Definitions.hex_93.hex_ec.Def_D1Bound5_Prove2MeTransfer_cachedSlice_138d3e3daa1e5a1455b3
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared14
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk01 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_21b12827d70018bdc702 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b8998931418a572899f0 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ae60312a98d7037499da (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_36ef8e5ef34290418048 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_138d3e3daa1e5a1455b3))))

end D1Bound5.PairLightPrepared14
end


