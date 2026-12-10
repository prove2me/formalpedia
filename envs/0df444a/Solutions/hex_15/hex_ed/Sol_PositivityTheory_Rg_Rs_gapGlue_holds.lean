-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.gapGlue_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:49:06.872624+00:00
-- url     : https://prove2.me/submissions/6711b30f-59f3-4204-ba56-e2d5a84e242c

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_f1.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightHaarMeasure
import Definitions.hex_de.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_GapPairings_GapGlue
import Theorems.hex_0c.hex_ab.Thm_PositivityTheory_Rg_Rs_JGapGlue_gap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep.CuspidalL2GL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.Rs
theorem _root_.solution : GapGlue := JGapGlue.gap
end PositivityTheory.Rg.Rs
