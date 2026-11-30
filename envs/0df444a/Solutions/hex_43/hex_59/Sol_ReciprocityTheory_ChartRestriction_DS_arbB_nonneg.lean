-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.arbB_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:19:50.155188+00:00
-- url     : https://prove2.me/submissions/db34c359-4370-4b9b-ab8a-837479aa8ffd

import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_fe.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryA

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
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_429215aeaf_15
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (r : ℝ) (g : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ arbB r g :=
  Real.smoothTransition.nonneg _
end ReciprocityTheory.ChartRestriction.DS
