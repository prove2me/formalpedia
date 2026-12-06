-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.CSD.splitDict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:10.970098+00:00
-- url     : https://prove2.me/submissions/4e948cc9-fc0a-423a-a4fa-f68ef661826f

import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_18.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitDictionaryHoldsStatement
import Definitions.hex_02.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FixedSpaceRankOne_SplitDict
import Theorems.hex_52.hex_6f.Thm_GlobalTheory_T_split_dictionary_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.CSD
open PositivityTheory.Rg.BcB.F.Eig
namespace PositivityTheory.Rg.BcB.F.Eig.CSD
theorem _root_.solution : SplitDict := GlobalTheory.T.split_dictionary_holds
end PositivityTheory.Rg.BcB.F.Eig.CSD
