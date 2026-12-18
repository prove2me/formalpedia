-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.model_existence_of_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:03.226189+00:00
-- url     : https://prove2.me/submissions/5c061031-fefa-4aa3-99b7-d7b8f2a868e9

import Definitions.hex_0e.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ModelExistenceOfSiegelSmall
import Definitions.hex_f0.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SmallSTop
import Definitions.hex_06.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ModelExistenceOfSiegel
import Theorems.hex_7c.hex_5a.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_smallS_of__b9ac1c9fb201
import Theorems.hex_82.hex_50.Thm_PositivityTheory_SiegelWeilFormula_Ald_chartFacts
import Theorems.hex_9d.hex_17.Thm_PositivityTheory_SiegelWeilFormula_Ald_model_existence_of_siegel_small
import Theorems.hex_45.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_Ald_sliceFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution (hG : SiegelSmall) : ModelEx := model_existence_of_siegel_small hG (smallS_of' chartFacts sliceFacts)
end PositivityTheory.SiegelWeilFormula.Ald
