-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.gap_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T09:48:14.839951+00:00
-- url     : https://prove2.me/submissions/cce9fca6-32ae-4e26-851c-0cc5585c3b36

import Definitions.hex_0c.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SqIntCritOf
import Definitions.hex_9c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr
import Definitions.hex_f9.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumHyperplanesComplementFlags
import Definitions.hex_b4.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_TopGap
import Theorems.hex_98.hex_f8.Thm_GlobalTheory_CompanionTheory_GapOpMain_gapOp
import Theorems.hex_73.hex_da.Thm_PositivityTheory_Rg_Rs_gap_of
import Theorems.hex_e5.hex_2f.Thm_PositivityTheory_Rg_Rs_latOf_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.Rs
theorem _root_.solution : Gap := gap_of latOf_holds GlobalTheory.CompanionTheory.GapOpMain.gapOp
end PositivityTheory.Rg.Rs
