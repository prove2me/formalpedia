-- Prove2me | Definitions.hex_85.hex_58.Def_FD1D_V5_Main
-- name    : FD1D_V5_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T00:43:30.350482+00:00
-- url     : https://prove2.me/theorems/8558b2e1-8f89-5d62-a5c7-24a4c519f95a
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Main.lean

import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
import Definitions.hex_a9.hex_00.Def_FD1D_V5_Complexity
set_option autoImplicit true
namespace FD1D.V5
noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology
def universalConstant : ℝ :=
  72000 / Real.log 2
structure FullFormalization (m : ℕ) (hm : 2 ≤ m) : Prop where
  countMarginal :
    ∀ (s0 : SpatialState m) (t : ℕ),
      Measure.map
          (fun path : ℕ → ContinuousProcess.ProcessState m =>
            spatialCount (treeDepth m) (path t).1)
          (ContinuousProcess.trajectoryLawFromState
            (L := treeDepth m) s0 (parameterA m : ℝ)
              (SupplyConfiguration.canonicalFallback (by omega))) =
        ((parameterizedKernel m (by omega)).iterate t
          (FiniteLaw.dirac
            (spatialCount (treeDepth m) s0))).toMeasure
  arbitraryInitialRMS :
    ∀ s0 : SpatialState m,
      Filter.limsup
          (ContinuousProcess.trajectoryRMSCostFromState m (by omega) s0)
          atTop ≤
        universalConstant * Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ)
  initializedFiniteHorizon :
    ∀ (N : ℕ), 2 * m ^ 2 ≤ N →
      ∀ (initial : RefreshSupply (treeDepth m) m)
        (demand : Fin m → ℝ),
        (∀ j, demand j ∈ Set.Icc (0 : ℝ) 1) →
          (∫ path : ℕ → ContinuousProcess.ProcessState m,
              ContinuousProcess.joinedTrajectoryAverageCost
                initial demand (parameterA m : ℝ) (by omega) N path
              ∂ContinuousProcess.trajectoryLaw
                (L := treeDepth m) (m := m)
                (parameterA m : ℝ)
                (SupplyConfiguration.canonicalFallback (by omega))) ≤
            universalConstant * Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ)
  balancedEveryHorizon :
    ∀ T : ℕ, 0 < T →
      Real.sqrt
          ((∑ t ∈ Finset.range T,
            ((parameterizedKernel m (by omega)).iterate t
              (Balanced.parameterizedLaw m)).expect
                (parameterizedSquaredCostEnvelope m)) / (T : ℝ)) ≤
        (2 + Real.sqrt (501 / 12)) *
          (parameterA m : ℝ) / (m : ℝ)
  resources : HierarchicalResourceGuarantees
end
end FD1D.V5


