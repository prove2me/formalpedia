-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.tg_mul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:50:50.351289+00:00
-- url     : https://prove2.me/submissions/d2707efc-3a7b-45cd-b8df-111fa702de78

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
namespace ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
theorem _root_.solution (a b : TG N) : (a * b).1 = triCoOf (upMat b.1 * upMat a.1) := rfl
end ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
