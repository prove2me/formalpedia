-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.joinedInitializationStepCost_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:46:36.339621+00:00
-- url     : https://prove2.me/submissions/0b382187-8c74-460f-8c99-bc4bedd84224

import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
import Theorems.hex_ac.hex_7a.Thm_FD1D_RefreshSupply_refresh_current_location_is_original


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (path : ℕ → ProcessState m) (j : Fin m) :
    joinedInitializationStepCost initial demand path j =
      |demand j - initial.location j| := by
  unfold joinedInitializationStepCost
  rw [RefreshSupply.refresh_current_location_is_original
    initial (coordinateRefreshSupply L (path 0).1) j.isLt]
end FD1D.V5.ContinuousProcess
