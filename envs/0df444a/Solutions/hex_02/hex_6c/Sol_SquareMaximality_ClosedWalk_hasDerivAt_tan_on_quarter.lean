-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.hasDerivAt_tan_on_quarter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:17:03.509952+00:00
-- url     : https://prove2.me/submissions/a428814e-64e4-48c0-80f8-1316fcf77864

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4)) :
    HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := by
  apply Real.hasDerivAt_tan_of_mem_Ioo
  exact ⟨by nlinarith [hθ.1, Real.pi_pos],
    by nlinarith [hθ.2, Real.pi_pos]⟩
end SquareMaximality.ClosedWalk
