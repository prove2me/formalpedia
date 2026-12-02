-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.intervalIntegrable_arctanLogDerivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:16:24.374595+00:00
-- url     : https://prove2.me/submissions/78685e56-2deb-4906-8977-0c6724dc461d

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_7a.hex_37.Thm_SquareMaximality_ClosedWalk_intervalIntegrable_arctan_div
import Theorems.hex_ad.hex_d5.Thm_SquareMaximality_ClosedWalk_intervalIntegrable_log_div_one_add_sq

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    IntervalIntegrable arctanLogDerivative volume 0 1 := by
  unfold arctanLogDerivative
  exact intervalIntegrable_arctan_div.add intervalIntegrable_log_div_one_add_sq
end SquareMaximality.ClosedWalk
