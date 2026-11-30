-- Prove2me | solution 1 for FD1D.V5.finite_horizon_expected_joinedTrajectoryCost_le_log_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:43:12.442366+00:00
-- url     : https://prove2.me/submissions/a72952ba-da04-4aaa-98bf-0f23c6710887

import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
import Definitions.hex_a9.hex_00.Def_FD1D_V5_Complexity
import Definitions.hex_85.hex_58.Def_FD1D_V5_Main
import Theorems.hex_b6.hex_1c.Thm_FD1D_HaarSupportNested_trans
import Theorems.hex_c4.hex_d1.Thm_FD1D_V5_ContinuousProcess_finite_horizon_expected_joinedTrajectoryCost_le_nine
import Theorems.hex_30.hex_4d.Thm_FD1D_V5_parameterA_cast_le_log_succ


set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace FD1D.V5
theorem _root_.solution
    {m N : ℕ} (hm : 2 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initial : RefreshSupply (treeDepth m) m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1) :
    (∫ path : ℕ → ContinuousProcess.ProcessState m,
        ContinuousProcess.joinedTrajectoryAverageCost initial demand
          (parameterA m : ℝ) (by omega) N path
          ∂ContinuousProcess.trajectoryLaw
            (L := treeDepth m) (m := m)
            (parameterA m : ℝ)
            (SupplyConfiguration.canonicalFallback (by omega))) ≤
      universalConstant * Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
  have hmpos : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  have ha := parameterA_cast_le_log_succ hm
  have hscaled :
      9 * (parameterA m : ℝ) ≤
        universalConstant * Real.log ((m + 1 : ℕ) : ℝ) := by
    calc
      9 * (parameterA m : ℝ) ≤
          9 * ((8000 / Real.log 2) *
            Real.log ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left ha (by norm_num)
      _ = universalConstant *
          Real.log ((m + 1 : ℕ) : ℝ) := by
        unfold universalConstant
        ring
  exact
    (ContinuousProcess.finite_horizon_expected_joinedTrajectoryCost_le_nine
      (by omega) hN initial demand hdemand).trans
      (div_le_div_of_nonneg_right hscaled hmpos.le)
end FD1D.V5
