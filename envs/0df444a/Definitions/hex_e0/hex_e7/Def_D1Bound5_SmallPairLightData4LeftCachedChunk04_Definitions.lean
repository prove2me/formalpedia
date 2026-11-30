-- Prove2me | Definitions.hex_e0.hex_e7.Def_D1Bound5_SmallPairLightData4LeftCachedChunk04_Definitions
-- name    : D1Bound5_SmallPairLightData4LeftCachedChunk04_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:54:15.379819+00:00
-- url     : https://prove2.me/theorems/e0e7f024-e531-4d79-abbb-59e1d9bf13bf
-- title:
--   Small Pair Light Data4Left Cached Chunk04
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared4.leftCachedChunk04`.
-- source:
--   D1Bound5/SmallPairLightData4LeftCachedChunk04.lean, lines 9-110, SHA-256 2620f63150380e60c5a1410281394b1aeb63b667d25f2b9004e6f2bd562f2cd7. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_20.hex_78.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7efa650528970fc6e253
import Definitions.hex_68.hex_56.Def_D1Bound5_Prove2MeTransfer_cachedSlice_16505d34181ec8ed894b
import Definitions.hex_10.hex_26.Def_D1Bound5_Prove2MeTransfer_cachedSlice_2e5a1326a0fd9fca2825
import Definitions.hex_21.hex_c5.Def_D1Bound5_Prove2MeTransfer_cachedSlice_1c8da9b3b873c0e77603
import Definitions.hex_69.hex_82.Def_D1Bound5_Prove2MeTransfer_cachedSlice_4a12568c683392903b24
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


noncomputable def leftCachedChunk04 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7efa650528970fc6e253 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_16505d34181ec8ed894b (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_2e5a1326a0fd9fca2825 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_1c8da9b3b873c0e77603 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_4a12568c683392903b24))))

end D1Bound5.PairLightPrepared4
end


