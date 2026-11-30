-- Prove2me | Definitions.hex_d7.hex_2a.Def_D1Bound5_SmallPairLightData6RightCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData6RightCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:54:29.608807+00:00
-- url     : https://prove2.me/theorems/d72a4b4e-4ddb-4733-b799-73e2aa932549
-- title:
--   Small Pair Light Data6Right Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared6.rightCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData6RightCachedChunk00.lean, lines 8-109, SHA-256 4bb3a16723bcab6d6f55d86afa3c6407a5cd201cc9e9e5dbcc0d75398b29a1dc. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_8e.hex_00.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7d5028b7636857a51606
import Definitions.hex_ae.hex_b6.Def_D1Bound5_Prove2MeTransfer_cachedSlice_dff54260277af4549379
import Definitions.hex_bf.hex_94.Def_D1Bound5_Prove2MeTransfer_cachedSlice_976095cda7bde8a4b11d
import Definitions.hex_bd.hex_11.Def_D1Bound5_Prove2MeTransfer_cachedSlice_229257555b4817f0a904
import Definitions.hex_fa.hex_d5.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7a9016f9546c720049ac
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def rightCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7d5028b7636857a51606 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_dff54260277af4549379 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_976095cda7bde8a4b11d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_229257555b4817f0a904 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7a9016f9546c720049ac))))

end D1Bound5.PairLightPrepared6
end


