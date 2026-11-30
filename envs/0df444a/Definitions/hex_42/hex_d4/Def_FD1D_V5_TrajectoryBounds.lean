-- Prove2me | Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
-- name    : FD1D_V5_TrajectoryBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T00:29:27.811153+00:00
-- url     : https://prove2.me/theorems/42d4c7fe-64d4-5fd6-9055-f902b548eaf8
-- title:
--   Trajectory Bounds
-- statement:
--   Definitions and structural lemmas for Trajectory Bounds, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TrajectoryBounds.lean

import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
set_option autoImplicit true
namespace FD1D.V5.ContinuousProcess
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology
variable {L m : ℕ}
def trajectoryRMSCostFromState
    (m : ℕ) (hm : 1 ≤ m) (s₀ : SpatialState m) (t : ℕ) : ℝ :=
  Real.sqrt
    (trajectoryExpectedSquaredCostFromState
      (L := treeDepth m) s₀ (parameterA m : ℝ) (by omega)
      (SupplyConfiguration.canonicalFallback (by omega)) t)
end
end FD1D.V5.ContinuousProcess


