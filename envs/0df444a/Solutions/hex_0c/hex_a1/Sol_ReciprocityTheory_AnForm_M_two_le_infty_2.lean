-- Prove2me | solution 2 for ReciprocityTheory.AnForm.M.two_le_infty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:21:50.567195+00:00
-- url     : https://prove2.me/submissions/c313bda9-cbf2-47e0-a81e-fa588eb1e475

import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Filter Topology FinHolAtlas
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
theorem solution : (2 : WithTop ℕ∞) ≤ ∞ := by 
  exact WithTop.coe_le_coe.mpr le_top
