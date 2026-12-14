-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.L1.omegaK_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:33:38.373666+00:00
-- url     : https://prove2.me/submissions/3a71475d-678a-4184-b323-313ec6ff6b30

import Mathlib
import Definitions.hex_dd.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGDefs
import Definitions.hex_bb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQuadInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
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
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
