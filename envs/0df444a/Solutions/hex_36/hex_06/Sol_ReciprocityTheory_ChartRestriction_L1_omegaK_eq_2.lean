-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.L1.omegaK_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:54:47.268838+00:00
-- url     : https://prove2.me/submissions/70c9336d-c696-467b-9aed-1488197f58b6

import Mathlib
import Definitions.hex_dd.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGDefs
import Definitions.hex_bb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQuadInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane
open NumberField IsDedekindDomain Formalism.L2.Th1.CM Neutral.HilbertClassField
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
theorem solution (d : ℕ) : omegaK d = (1 + sqD d) / 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
