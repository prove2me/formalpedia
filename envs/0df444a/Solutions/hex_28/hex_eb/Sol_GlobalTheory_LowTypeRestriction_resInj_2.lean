-- Prove2me | solution 2 for GlobalTheory.LowTypeRestriction.resInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:06.420252+00:00
-- url     : https://prove2.me/submissions/260f479a-5eea-4d7c-a8ff-96fb20410501

import Mathlib
import Definitions.hex_ff.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResInjOfDetermined
import Definitions.hex_7b.hex_ea.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityChar
import Definitions.hex_b2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypesStatement
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminedByLowTypes
import Theorems.hex_16.hex_52.Thm_GlobalTheory_LowTypeRestriction_determinedByLowTypes
import Theorems.hex_2b.hex_1f.Thm_GlobalTheory_LowTypeRestriction_resInj_of_determined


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityAt.ResInj := resInj_of_determined determinedByLowTypes
end GlobalTheory.LowTypeRestriction
