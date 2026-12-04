-- Prove2me | solution 1 for PositivityTheory.Sph.M2.locMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:58:20.279228+00:00
-- url     : https://prove2.me/submissions/7e346053-5789-4bea-bb36-32e86e01c832

import Definitions.hex_c2.hex_56.Def_Development_WeilBound_ThetaLifts_SphericalLattices_OrdDetUniformizerImageEq
import Definitions.hex_07.hex_40.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemRangeOfEntries
import Definitions.hex_1c.hex_bc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IntMFromBlocks
import Definitions.hex_f5.hex_82.Def_Development_WeilBound_ThetaLifts_SphericalLattices_OneAddNe
import Definitions.hex_30.hex_ea.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocMod
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bb.hex_b7.Thm_PositivityTheory_Sph_M2_gen
import Theorems.hex_df.hex_e1.Thm_PositivityTheory_Sph_M2_locComm
import Theorems.hex_28.hex_33.Thm_PositivityTheory_Sph_M2_locMod_of
import Theorems.hex_bb.hex_8e.Thm_PositivityTheory_Sph_M2_zCount


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
namespace PositivityTheory.Sph.M2
theorem _root_.solution : LocModSt := locMod_of locComm zCount gen
end PositivityTheory.Sph.M2
