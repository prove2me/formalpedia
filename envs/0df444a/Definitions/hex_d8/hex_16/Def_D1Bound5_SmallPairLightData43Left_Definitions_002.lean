-- Prove2me | Definitions.hex_d8.hex_16.Def_D1Bound5_SmallPairLightData43Left_Definitions_002
-- name    : D1Bound5_SmallPairLightData43Left_Definitions_002
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:45:22.243915+00:00
-- url     : https://prove2.me/theorems/d816edea-5151-4fa2-a693-7006d919a352
-- title:
--   Small Pair Light Data43Left 002
-- statement:
--   Exact finite data for the small-pair square tests and mutation graphs. The named objects in this bundle include `PairLightPrepared43.leftCached`.
-- source:
--   D1Bound5/SmallPairLightData43Left.lean, lines 520-1003, SHA-256 fe5cf826078feacc3260d2508e813308329947bff39d67fdf3317016b5534f8a. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_66.hex_4d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b82663c51447cdf2fe5a
import Definitions.hex_81.hex_45.Def_D1Bound5_Prove2MeTransfer_cachedSlice_e3e5b52be335740e47cd
import Definitions.hex_96.hex_d8.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c0d46ee1eefd5da3fbbe
import Definitions.hex_a7.hex_9f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_08ff4c299aa6683e5d1f
import Definitions.hex_6b.hex_bc.Def_D1Bound5_Prove2MeTransfer_cachedSlice_12b234e54f0e86b118ec
import Definitions.hex_be.hex_a3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c3fc350993a60a3c7768
import Definitions.hex_62.hex_80.Def_D1Bound5_Prove2MeTransfer_cachedSlice_a4b624e661df992e7757
import Definitions.hex_34.hex_90.Def_D1Bound5_Prove2MeTransfer_cachedSlice_16d84c00629622e11d04
import Definitions.hex_19.hex_ea.Def_D1Bound5_Prove2MeTransfer_cachedSlice_e6ac9be9696a91003a52
import Definitions.hex_64.hex_18.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ef14b90de51aed16e241
import Definitions.hex_44.hex_cd.Def_D1Bound5_Prove2MeTransfer_cachedSlice_4bd4334223d19ad7ec3e
import Definitions.hex_63.hex_6d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_bffd3794cb272ef76244
import Definitions.hex_13.hex_bf.Def_D1Bound5_Prove2MeTransfer_cachedSlice_08c34e12c54fc250a83c
import Definitions.hex_4d.hex_62.Def_D1Bound5_Prove2MeTransfer_cachedSlice_5241be56bbc0d347b0a6
import Definitions.hex_e8.hex_a3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_548767d0d41c7614701d
import Definitions.hex_8f.hex_6c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ab0a3820945d385401f8
import Definitions.hex_77.hex_16.Def_D1Bound5_Prove2MeTransfer_cachedSlice_d21f7ea4fffa8ee7659c
import Definitions.hex_87.hex_22.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b2c01d2b81820006b4e2
import Definitions.hex_88.hex_70.Def_D1Bound5_Prove2MeTransfer_cachedSlice_82efd0d75e27b12a62ca
import Definitions.hex_bd.hex_d1.Def_D1Bound5_Prove2MeTransfer_cachedSlice_10c0f254e584e575a9a6
import Definitions.hex_d9.hex_3e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_a0f8b0bd17ae33b1f706
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared43
set_option maxRecDepth 100000
set_option maxHeartbeats 0





def leftCached : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b82663c51447cdf2fe5a (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_e3e5b52be335740e47cd (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c0d46ee1eefd5da3fbbe (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_08ff4c299aa6683e5d1f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_12b234e54f0e86b118ec (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c3fc350993a60a3c7768 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_a4b624e661df992e7757 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_16d84c00629622e11d04 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_e6ac9be9696a91003a52 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ef14b90de51aed16e241 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_4bd4334223d19ad7ec3e (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_bffd3794cb272ef76244 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_08c34e12c54fc250a83c (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_5241be56bbc0d347b0a6 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_548767d0d41c7614701d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ab0a3820945d385401f8 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_d21f7ea4fffa8ee7659c (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b2c01d2b81820006b4e2 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_82efd0d75e27b12a62ca (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_10c0f254e584e575a9a6 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_a0f8b0bd17ae33b1f706))))))))))))))))))))



end D1Bound5.PairLightPrepared43
end


