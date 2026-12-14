-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Xi.J2.cont_ins
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:46:38.954302+00:00
-- url     : https://prove2.me/submissions/88bfae17-aa8c-4ca8-beec-d5437718a79b

import Mathlib
import Definitions.hex_f6.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_VolumeUnivFinZero
import Definitions.hex_92.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_CriticalExponentSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Module
open scoped ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open ReciprocityTheory.ChartRestriction.DS.Xi.J2
theorem solution (p m : ℕ) : Continuous fun z : ℂ × TDom p m =>
    ((z.2.1, Fin.cons z.1 z.2.2.1, z.2.2.2) : Xp (p + 1) m) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
