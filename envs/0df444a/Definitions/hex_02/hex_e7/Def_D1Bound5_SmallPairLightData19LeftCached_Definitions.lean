-- Prove2me | Definitions.hex_02.hex_e7.Def_D1Bound5_SmallPairLightData19LeftCached_Definitions
-- name    : D1Bound5_SmallPairLightData19LeftCached_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-23T23:35:25.47431+00:00
-- url     : https://prove2.me/theorems/02e79ca5-5e2e-4547-9ebf-477ffeae560f
-- title:
--   Small Pair Light Data19Left Cached
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared19.leftCached`.
-- source:
--   D1Bound5/SmallPairLightData19LeftCached.lean, lines 8-455, SHA-256 54f65cb170b1a717efe70c45dd4225d31ba01dd05f2bc5d5cdf530f10fa7c465. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_8f.hex_85.Def_D1Bound5_Prove2MeTransfer_cachedSlice_4e0209cf707f65addc82
import Definitions.hex_69.hex_5f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8ef74b63902f58d66c87
import Definitions.hex_29.hex_d6.Def_D1Bound5_Prove2MeTransfer_cachedSlice_17a2bf2d7170dce1bad4
import Definitions.hex_22.hex_e0.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8290471f5d51e0294b51
import Definitions.hex_19.hex_03.Def_D1Bound5_Prove2MeTransfer_cachedSlice_1c2c10fdf0cbe3562271
import Definitions.hex_d6.hex_a0.Def_D1Bound5_Prove2MeTransfer_cachedSlice_68a245d8d4785f375155
import Definitions.hex_a1.hex_9c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_1d72b2d008666882f6ff
import Definitions.hex_de.hex_a1.Def_D1Bound5_Prove2MeTransfer_cachedSlice_30cde966a5998041365e
import Definitions.hex_af.hex_96.Def_D1Bound5_Prove2MeTransfer_cachedSlice_822c9aac62d9e32daadf
import Definitions.hex_9a.hex_65.Def_D1Bound5_Prove2MeTransfer_cachedSlice_f8dd9adf8673a79869c0
import Definitions.hex_86.hex_46.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3e455de95727a104acd5
import Definitions.hex_e6.hex_5b.Def_D1Bound5_Prove2MeTransfer_cachedSlice_65feb9d55f1ba5c58b3e
import Definitions.hex_7c.hex_f7.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c2a5ca83f23ea9bcf8a7
import Definitions.hex_34.hex_be.Def_D1Bound5_Prove2MeTransfer_cachedSlice_f637e86a9ef8a6ff4eba
import Definitions.hex_52.hex_50.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c65a39f7f39f1879145e
import Definitions.hex_5e.hex_30.Def_D1Bound5_Prove2MeTransfer_cachedSlice_369192e3322ab9da7533
import Definitions.hex_da.hex_dd.Def_D1Bound5_Prove2MeTransfer_cachedSlice_50df7495ab18c179850a
import Definitions.hex_b9.hex_49.Def_D1Bound5_Prove2MeTransfer_cachedSlice_e18b35e9417efe038590
import Definitions.hex_bf.hex_04.Def_D1Bound5_Prove2MeTransfer_cachedSlice_37694e8f6b28b3d2dd4a
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared19
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option compiler.extract_closed false

def leftCached : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_4e0209cf707f65addc82 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8ef74b63902f58d66c87 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_17a2bf2d7170dce1bad4 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8290471f5d51e0294b51 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_1c2c10fdf0cbe3562271 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_68a245d8d4785f375155 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_1d72b2d008666882f6ff (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_30cde966a5998041365e (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_822c9aac62d9e32daadf (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_f8dd9adf8673a79869c0 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3e455de95727a104acd5 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_65feb9d55f1ba5c58b3e (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c2a5ca83f23ea9bcf8a7 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_f637e86a9ef8a6ff4eba (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c65a39f7f39f1879145e (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_369192e3322ab9da7533 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_50df7495ab18c179850a (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_e18b35e9417efe038590 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_37694e8f6b28b3d2dd4a))))))))))))))))))

end D1Bound5.PairLightPrepared19
end


