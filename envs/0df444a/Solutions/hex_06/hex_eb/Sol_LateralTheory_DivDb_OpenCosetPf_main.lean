-- Prove2me | solution 1 for LateralTheory.DivDb.OpenCosetPf.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:48:41.415879+00:00
-- url     : https://prove2.me/submissions/aaea3c80-818b-43fc-8abf-a48cdf5ce282

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_7b.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CosetOfCover
import Definitions.hex_70.hex_dd.Def_Development_EtaleCohomology_DivisorCycles_OpenCosetPf
import Theorems.hex_58.hex_c9.Thm_UpperTheory_Reformulated_B_Qn18_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.OpenCosetPf
open LateralTheory.DivDb
namespace LateralTheory.DivDb.OpenCosetPf
theorem _root_.solution (hChain : Chain) : OpenCoset :=
  _root_.UpperTheory.Reformulated.B.Qn18.main hChain
end LateralTheory.DivDb.OpenCosetPf
