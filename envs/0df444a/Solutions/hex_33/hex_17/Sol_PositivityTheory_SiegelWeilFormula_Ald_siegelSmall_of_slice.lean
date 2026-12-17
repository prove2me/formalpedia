-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.siegelSmall_of_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:02:31.022291+00:00
-- url     : https://prove2.me/submissions/ffa9f387-bffc-4315-8523-a0a2e7548254

import Definitions.hex_27.hex_d7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_Siegel
import Definitions.hex_78.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DiagonalColumns_AdChar
import Definitions.hex_ce.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelP
import Theorems.hex_00.hex_3a.Thm_PositivityTheory_SiegelWeilFormula_Ald_Ldx_adaptedChar
import Theorems.hex_a1.hex_a5.Thm_PositivityTheory_SiegelWeilFormula_Ald_siegelSmall_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution (hF : SliceFacts) : SiegelSmall := siegelSmall_of hF Ldx.adaptedChar
end PositivityTheory.SiegelWeilFormula.Ald
