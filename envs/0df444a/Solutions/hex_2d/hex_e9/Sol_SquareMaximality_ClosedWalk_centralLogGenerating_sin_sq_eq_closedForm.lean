-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.centralLogGenerating_sin_sq_eq_closedForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:18:50.892161+00:00
-- url     : https://prove2.me/submissions/e5d3021c-ad8c-4797-94a5-129124b6a1ce

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_5e.hex_bb.Thm_SquareMaximality_ClosedWalk_centralLogGenerating_eq_closedForm_of_mem_Icc

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (θ : ℝ) :
    centralLogGenerating (Real.sin θ ^ 2) =
      centralLogClosedForm (Real.sin θ ^ 2) := by
  apply centralLogGenerating_eq_closedForm_of_mem_Icc
  exact ⟨sq_nonneg _, Real.sin_sq_le_one θ⟩
end SquareMaximality.ClosedWalk
