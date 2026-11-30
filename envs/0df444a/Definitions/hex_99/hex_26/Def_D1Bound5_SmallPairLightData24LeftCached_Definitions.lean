-- Prove2me | Definitions.hex_99.hex_26.Def_D1Bound5_SmallPairLightData24LeftCached_Definitions
-- name    : D1Bound5_SmallPairLightData24LeftCached_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-23T23:34:03.351197+00:00
-- url     : https://prove2.me/theorems/992630a1-de11-4426-86be-6049618529b7
-- title:
--   Small Pair Light Data24Left Cached
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared24.leftCached`.
-- source:
--   D1Bound5/SmallPairLightData24LeftCached.lean, lines 8-455, SHA-256 ac6d1d8851ba790027cf4e0c1f8fd0170367d364294aebda7edef31e4840c5c7. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_dc.hex_18.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b705fa1ec3707cc1392d
import Definitions.hex_05.hex_0f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_f1a472ae029696ee00f1
import Definitions.hex_63.hex_fb.Def_D1Bound5_Prove2MeTransfer_cachedSlice_36f4a23fba8400b3975b
import Definitions.hex_94.hex_e6.Def_D1Bound5_Prove2MeTransfer_cachedSlice_921f378d1bde1146186a
import Definitions.hex_0c.hex_ae.Def_D1Bound5_Prove2MeTransfer_cachedSlice_278bd9c84ed04e1f773d
import Definitions.hex_29.hex_21.Def_D1Bound5_Prove2MeTransfer_cachedSlice_efb6ad1c2310bb611264
import Definitions.hex_28.hex_66.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7d8396ed7960af58a390
import Definitions.hex_e4.hex_b7.Def_D1Bound5_Prove2MeTransfer_cachedSlice_bb1bf577235da01b4a35
import Definitions.hex_00.hex_36.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6bbe534fae5383a6192d
import Definitions.hex_e0.hex_6c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_0006a1ad13e44d7f94d9
import Definitions.hex_b3.hex_82.Def_D1Bound5_Prove2MeTransfer_cachedSlice_796445e4475954b60cf4
import Definitions.hex_37.hex_05.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b4a49a07508a0bdaad4c
import Definitions.hex_ea.hex_42.Def_D1Bound5_Prove2MeTransfer_cachedSlice_debd4b47ebca9f7466ce
import Definitions.hex_41.hex_b3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3778bdba8dd43ae0f921
import Definitions.hex_11.hex_28.Def_D1Bound5_Prove2MeTransfer_cachedSlice_d12fdb08d6cb26343fa3
import Definitions.hex_2a.hex_d4.Def_D1Bound5_Prove2MeTransfer_cachedSlice_05fefb1b8e7345ca7af5
import Definitions.hex_e2.hex_06.Def_D1Bound5_Prove2MeTransfer_cachedSlice_57cca6b011f575d5c984
import Definitions.hex_60.hex_2f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_11b9fe706d4d7b79532b
import Definitions.hex_e8.hex_68.Def_D1Bound5_Prove2MeTransfer_cachedSlice_d995d20b84357200e178
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared24
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option compiler.extract_closed false

def leftCached : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b705fa1ec3707cc1392d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_f1a472ae029696ee00f1 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_36f4a23fba8400b3975b (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_921f378d1bde1146186a (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_278bd9c84ed04e1f773d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_efb6ad1c2310bb611264 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7d8396ed7960af58a390 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_bb1bf577235da01b4a35 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6bbe534fae5383a6192d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_0006a1ad13e44d7f94d9 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_796445e4475954b60cf4 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b4a49a07508a0bdaad4c (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_debd4b47ebca9f7466ce (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3778bdba8dd43ae0f921 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_d12fdb08d6cb26343fa3 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_05fefb1b8e7345ca7af5 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_57cca6b011f575d5c984 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_11b9fe706d4d7b79532b _root_.D1Bound5.Prove2MeTransfer.cachedSlice_d995d20b84357200e178))))))))))))))))))

end D1Bound5.PairLightPrepared24
end


