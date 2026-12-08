-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.continuous_rmulPR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:24:09.844466+00:00
-- url     : https://prove2.me/submissions/a3270261-c2a1-42db-9358-966fa722df40

import Definitions.hex_15.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CorePInvInUJ
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_c8.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarRight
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
theorem solution (G : Matrix (Fin n) (Fin n) ℂ) : Continuous (rmulPR G) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold rmulPR; first | fun_prop | continuity | measurability | simp_all | aesop)
