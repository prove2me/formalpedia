-- Prove2me | solution 1 for GlobalTheory.LowTypeRestriction.resInj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:42:12.611564+00:00
-- url     : https://prove2.me/submissions/c90054a7-cf11-494f-abe6-03ec38a7d3f3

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
theorem solution : GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityAt.ResInj := by
  exact resInj_of_determined determinedByLowTypes
