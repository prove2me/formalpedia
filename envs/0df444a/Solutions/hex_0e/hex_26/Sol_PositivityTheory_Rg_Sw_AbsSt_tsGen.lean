-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.tsGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:29:03.45414+00:00
-- url     : https://prove2.me/submissions/f13bb925-4f73-4bef-8ae0-7637ca6967cb

import Definitions.hex_aa.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TsGenOf
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TsGen
import Theorems.hex_9d.hex_f7.Thm_PositivityTheory_Rg_Sw_AbsSt_tsGen_of
import Theorems.hex_5d.hex_75.Thm_PositivityTheory_Rg_Sw_AbsSt_tsbFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : Iwa → CayleyBlocksInvertible → KAK → Mult → SecZero → DerivativeVacuumDilations → HolParam → LC → TSGen :=
  fun _ hD hK hM hS hDF hH hLC => tsGen_of hD hK hM hS hDF hH hLC tsbFacts
end PositivityTheory.Rg.Sw.AbsSt
