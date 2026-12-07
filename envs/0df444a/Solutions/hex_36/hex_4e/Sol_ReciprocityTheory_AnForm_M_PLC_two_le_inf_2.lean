-- Prove2me | solution 2 for ReciprocityTheory.AnForm.M.PLC.two_le_inf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:21:50.594461+00:00
-- url     : https://prove2.me/submissions/93350e77-14d3-4089-a2d9-b7c49e1d718a

import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_cc.hex_c9.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.M.PLC
variable {X : Type} [TopologicalSpace X]
theorem solution : (2 : WithTop ℕ∞) ≤ ∞ := by 
  exact WithTop.coe_le_coe.mpr le_top
