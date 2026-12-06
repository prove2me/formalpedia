-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.crLem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:30:18.940083+00:00
-- url     : https://prove2.me/submissions/477bfbf4-d8f6-475d-ba2f-b3078b2a7c15

import Definitions.hex_c4.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CauchyRiemannDerivativeEq
import Definitions.hex_e3.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ExistsMulConjTransposeEqOfPosDef
import Definitions.hex_9e.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CmiMulCm
import Definitions.hex_e8.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CauchyRiemannFacts
import Definitions.hex_c6.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CrLem
import Theorems.hex_75.hex_ff.Thm_PositivityTheory_Rg_Sw_HSt_CRSec_locSec
import Theorems.hex_90.hex_bb.Thm_PositivityTheory_Rg_Sw_HSt_CR_crLem_of
import Theorems.hex_73.hex_3e.Thm_PositivityTheory_Rg_Sw_HSt_CR_cra2
import Theorems.hex_85.hex_9b.Thm_PositivityTheory_Rg_Sw_HSt_fib
import Theorems.hex_97.hex_7c.Thm_PositivityTheory_Rg_Sw_HSt_locSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution : CRLem := CR.crLem_of locSec fib CR.cra2
end PositivityTheory.Rg.Sw.HSt
