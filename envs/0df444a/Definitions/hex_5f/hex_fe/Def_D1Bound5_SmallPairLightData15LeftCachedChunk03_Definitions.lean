-- Prove2me | Definitions.hex_5f.hex_fe.Def_D1Bound5_SmallPairLightData15LeftCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData15LeftCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:49:23.248233+00:00
-- url     : https://prove2.me/theorems/5ffefd2c-4d07-4047-ab51-59882f7bffd2
-- title:
--   Small Pair Light Data15Left Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared15.leftCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData15LeftCachedChunk03.lean, lines 7-129, SHA-256 cd518c41e9bcb42dc1afea94522e6cc646fab54f1c2b99b9a747bcc07bd8c32e. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_b0.hex_6a.Def_D1Bound5_Prove2MeTransfer_cachedSlice_08dda033e5fbc055f60c
import Definitions.hex_07.hex_c3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6def66012082db972c87
import Definitions.hex_77.hex_f4.Def_D1Bound5_Prove2MeTransfer_cachedSlice_fda18cba96f6a3be7737
import Definitions.hex_bd.hex_bf.Def_D1Bound5_Prove2MeTransfer_cachedSlice_35e3a8c6289042e2a926
import Definitions.hex_fa.hex_0e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c082f19a6952ca1a0a36
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_08dda033e5fbc055f60c (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6def66012082db972c87 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_fda18cba96f6a3be7737 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_35e3a8c6289042e2a926 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c082f19a6952ca1a0a36))))

end D1Bound5.PairLightPrepared15
end


