-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCostFromState_eq_spatial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:02:49.326413+00:00
-- url     : https://prove2.me/submissions/bf1b8b73-7d32-4a59-a245-31fe3e9e01f8

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Theorems.hex_c7.hex_80.Thm_FD1D_V5_ContinuousProcess_trajectoryExpectedSquaredCostFrom_eq_spatial

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (s₀ : SpatialState m) (a : ℝ) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    trajectoryExpectedSquaredCostFromState (L := L) s₀ a hm fallback t =
      ∫ s : SpatialState m,
        Dynamics.actualConfigurationSquaredCost
          a hm (toConfiguration L s)
          ∂spatialLawFromState (L := L) s₀ a fallback t := by
  exact trajectoryExpectedSquaredCostFrom_eq_spatial
    (Measure.dirac s₀) a hm fallback t
end FD1D.V5.ContinuousProcess
