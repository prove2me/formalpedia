-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F5.finFamOf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:35:27.042727+00:00
-- url     : https://prove2.me/submissions/b8a04d27-b664-40a5-93c5-568356db80d9

import Definitions.hex_93.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShapeMemBounded
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_6c.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_PFinFamOf
import Theorems.hex_aa.hex_31.Thm_GlobalTheory_CompanionTheory_FinFamAssembly_finFamOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5
namespace PositivityTheory.Rg.BcB.F.F5
theorem _root_.solution : FinFamOf := GlobalTheory.CompanionTheory.FinFamAssembly.finFamOf
end PositivityTheory.Rg.BcB.F.F5
