-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.L1.norm_unramifiedField_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:36.732668+00:00
-- url     : https://prove2.me/submissions/c615c0a5-6a56-47c3-beac-58d722655cea

import Mathlib
import Definitions.hex_7d.hex_9e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ExistsTeichmullerRepModPrime
import Definitions.hex_81.hex_58.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_MuMEvalPowEqZero
import Definitions.hex_7d.hex_5a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ExistsExtendEndomorphismFractions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM
variable (l : ℕ) [Fact l.Prime]
theorem solution (x : Kmu l) : ‖x‖ = ‖(x : ℂ_[l])‖ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
