-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Xi.OSAux.bco_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:56:17.46657+00:00
-- url     : https://prove2.me/submissions/9cfcfa77-421c-4e77-8553-fe47a93b0ebe

import Definitions.hex_bf.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_Imports
import Definitions.hex_c1.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_RhoSqInsSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open ReciprocityTheory.ChartRestriction.DS.Xi.OSAux
theorem solution {p m : ℕ} (x : Xp p m) (l : Fin (p + 1)) :
    bco x l = (((-(∑ i, ‖x.2.2.1 i‖ ^ 2) / 2 : ℝ)) : ℂ) + (x.2.2.2 : ℂ) * Complex.I - bS x l := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
