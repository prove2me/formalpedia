-- Prove2me | Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
-- name    : FD1D_V5_JoinedTrajectory
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T00:35:33.68054+00:00
-- url     : https://prove2.me/theorems/8be8533e-48bb-5777-82ad-3c8da778922a
-- title:
--   Joined Trajectory
-- statement:
--   Definitions and structural lemmas for Joined Trajectory, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean

import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
namespace FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
namespace V5.ContinuousProcess
variable {L m : ℕ}
def coordinateRefreshSupply (L : ℕ) (s : SpatialState m) :
    RefreshSupply L m where
  location j := s j
  leaf := spatialLeaves L s
  location_mem_unit j := (s j).property
def joinedInitializationTerminal
    (initial : RefreshSupply L m)
    (path : ℕ → ProcessState m) : RefreshSupply L m :=
  initial.refresh (coordinateRefreshSupply L (path 0).1) m
def joinedInitializationStepCost
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (path : ℕ → ProcessState m) (j : Fin m) : ℝ :=
  |demand j -
    (initial.refresh
      (coordinateRefreshSupply L (path 0).1) j.val).location j|
def joinedTrajectoryAverageCost
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (a : ℝ) (hm : 0 < m) (N : ℕ)
    (path : ℕ → ProcessState m) : ℝ :=
  ((∑ j, joinedInitializationStepCost initial demand path j) +
      ∑ t ∈ Finset.range (N - m),
        processCost L a (SupplyConfiguration.canonicalFallback hm) (path t)) /
    (N : ℝ)
end ContinuousProcess
end V5
end
end FD1D


