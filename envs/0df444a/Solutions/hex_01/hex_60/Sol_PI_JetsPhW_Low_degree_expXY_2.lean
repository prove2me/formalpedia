-- Prove2me | solution 2 for PI.JetsPhW.Low.degree_expXY
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:40.097489+00:00
-- url     : https://prove2.me/submissions/1392cb1a-ecbc-4a95-abc2-f433d8831f6c

import Mathlib
import Definitions.hex_55.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_CoeffSubstOfDegreeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.JetsPhW PI.JetsPhW.Low
variable {K : Type*} [CommRing K]
theorem solution : Finsupp.degree bivariateExponentMonomial = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
