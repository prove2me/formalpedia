-- Prove2me | solution 1 for PositivityTheory.KB.sInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:12.70654+00:00
-- url     : https://prove2.me/submissions/b6a9ca91-875b-4648-9eaf-125c66ae4983

import Definitions.hex_30.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridge
import Definitions.hex_84.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SInvOf
import Definitions.hex_72.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SInv
import Theorems.hex_18.hex_26.Thm_PositivityTheory_KB_sChain
import Theorems.hex_eb.hex_f2.Thm_PositivityTheory_KB_sEv
import Theorems.hex_5a.hex_70.Thm_PositivityTheory_KB_sInv_of
import Theorems.hex_3c.hex_fa.Thm_PositivityTheory_KB_sPsi
import Theorems.hex_41.hex_88.Thm_PositivityTheory_KB_sStokes_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB
namespace PositivityTheory.KB
theorem _root_.solution : SInv := sInv_of sChain sEv sPsi sStokes_of
end PositivityTheory.KB
