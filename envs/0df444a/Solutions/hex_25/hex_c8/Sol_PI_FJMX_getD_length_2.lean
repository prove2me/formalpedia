-- Prove2me | solution 2 for PI.FJMX.getD_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:09.368741+00:00
-- url     : https://prove2.me/submissions/5b4a601f-02d3-47c3-91bd-6711a91250c6

import Definitions.hex_77.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_JointMultOfSteps
import Definitions.hex_f7.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ExistGen
import Definitions.hex_79.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ExistWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial FockH1Action PI.FJM
noncomputable section
open PI PI.FJMX
theorem solution (α : List ℕ) : α.getD α.length 0 = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
