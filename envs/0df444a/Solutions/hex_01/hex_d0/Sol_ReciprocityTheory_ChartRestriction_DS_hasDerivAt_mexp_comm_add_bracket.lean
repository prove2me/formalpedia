-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.hasDerivAt_mexp_comm_add_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:30:15.421877+00:00
-- url     : https://prove2.me/submissions/92c6e2d5-4f9f-41d7-afed-0067be496f9b

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_ab.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HasDerivAtMexpCommAddBracket
import Theorems.hex_5d.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_hasDerivAt_exp_comm_add_bracket

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (A V X : Matrix (Fin n) (Fin n) ℂ) (h : Commute A V) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (A + s • (V + (X * A - A * X))))
      (NormedSpace.exp A * V + (X * NormedSpace.exp A - NormedSpace.exp A * X)) 0 := by
  exact hasDerivAt_exp_comm_add_bracket A V X h
end ReciprocityTheory.ChartRestriction.DS
