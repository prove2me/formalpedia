-- Prove2me | Definitions.hex_1c.hex_50.Def_D1Bound5_SmallPairLightData4RightCachedChunk04_Definitions
-- name    : D1Bound5_SmallPairLightData4RightCachedChunk04_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:02:21.30632+00:00
-- url     : https://prove2.me/theorems/1c507e9b-087e-45f8-95f7-45c1f8e07c6a
-- title:
--   Small Pair Light Data4Right Cached Chunk04
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared4.rightCachedChunk04`.
-- source:
--   D1Bound5/SmallPairLightData4RightCachedChunk04.lean, lines 9-110, SHA-256 b085ef08209e1c49897d92062934ad99fb18d244e1f6afd76a8c153af764a072. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_26.hex_0e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ac9cd4699b3e8260206f
import Definitions.hex_e1.hex_c1.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3c58cbda8a646378bc62
import Definitions.hex_88.hex_45.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8b65d17c756a9a9da09c
import Definitions.hex_c2.hex_41.Def_D1Bound5_Prove2MeTransfer_cachedSlice_aee8c469af4f251bd3a1
import Definitions.hex_f3.hex_6d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_a04fee669f2e8cfbc1c2
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


noncomputable def rightCachedChunk04 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ac9cd4699b3e8260206f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3c58cbda8a646378bc62 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8b65d17c756a9a9da09c (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_aee8c469af4f251bd3a1 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_a04fee669f2e8cfbc1c2))))

end D1Bound5.PairLightPrepared4
end


