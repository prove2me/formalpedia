-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.sineLogTerm_integrable_restrict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:16:17.681299+00:00
-- url     : https://prove2.me/submissions/39e86bc5-572f-4514-a805-01ae20ed5872

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_ec.hex_bd.Thm_SquareMaximality_ClosedWalk_sineLogTerm_continuous

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (n : ℕ) :
    Integrable (sineLogTerm n)
      (volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))) := by
  exact ((sineLogTerm_continuous n).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
end SquareMaximality.ClosedWalk
