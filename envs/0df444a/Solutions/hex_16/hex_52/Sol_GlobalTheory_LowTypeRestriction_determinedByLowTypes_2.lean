-- Prove2me | solution 2 for GlobalTheory.LowTypeRestriction.determinedByLowTypes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:24.659233+00:00
-- url     : https://prove2.me/submissions/57258e4d-d4be-46e8-85a9-d7d9c020665f

import Mathlib
import Definitions.hex_ff.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResInjOfDetermined
import Definitions.hex_7b.hex_ea.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityChar
import Definitions.hex_b2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypesStatement
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminedByLowTypes
import Theorems.hex_8c.hex_52.Thm_GlobalTheory_T_multiplicitySpace_eq_zero_of_lowestKTypes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LowTypeRestriction
namespace GlobalTheory.LowTypeRestriction
theorem _root_.solution : DeterminedByLowTypes := GlobalTheory.T.multiplicitySpace_eq_zero_of_lowestKTypes
end GlobalTheory.LowTypeRestriction
