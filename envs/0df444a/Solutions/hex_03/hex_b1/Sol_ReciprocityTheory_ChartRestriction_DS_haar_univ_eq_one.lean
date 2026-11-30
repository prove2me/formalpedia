-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.haar_univ_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:33:39.724738+00:00
-- url     : https://prove2.me/submissions/31ddec18-fe0a-48e9-af3d-96192e8b5070

import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_da.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumInnerBasisSqEqAdjoint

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
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) : dk ε Set.univ = 1 := by
  unfold dk
  rw [Measure.smul_apply, smul_eq_mul]
  first
  | exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr (NeZero.ne _)) (measure_ne_top _ _)
  | exact ENNReal.inv_mul_cancel (measure_univ_pos.mpr (NeZero.ne _)).ne' (measure_ne_top _ _)
  | exact ENNReal.inv_mul_cancel (IsOpenPosMeasure.open_pos _ isOpen_univ Set.univ_nonempty).ne' (measure_ne_top _ _)
end ReciprocityTheory.ChartRestriction.DS
