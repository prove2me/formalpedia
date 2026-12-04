-- Prove2me | solution 1 for GlobalTheory.LowTypeRestriction.determinedByLowTypes
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:21:28.681237+00:00
-- url     : https://prove2.me/submissions/192967fe-b2eb-4e72-a383-56284ad8342f

import Mathlib
import Definitions.hex_ff.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResInjOfDetermined
import Definitions.hex_7b.hex_ea.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityChar
import Definitions.hex_b2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypesStatement
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminedByLowTypes
import Theorems.hex_63.hex_38.Thm_GlobalTheory_LowTypeDetermined_eq_zero_of_lowT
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

theorem solution : DeterminedByLowTypes := by
  exact GlobalTheory.LowTypeDetermined.eq_zero_of_lowT
