-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.joinedInitializationTerminal_location
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:38:05.003668+00:00
-- url     : https://prove2.me/submissions/8caa5ee5-7a43-411a-90ca-f353b7ba9c47

import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
import Theorems.hex_97.hex_04.Thm_FD1D_V5_ContinuousProcess_refresh_coordinateRefreshSupply_location

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (initial : RefreshSupply L m)
    (path : ℕ → ProcessState m) (j : Fin m) :
    (joinedInitializationTerminal initial path).location j = (path 0).1 j := by
  exact refresh_coordinateRefreshSupply_location initial (path 0).1 j
end FD1D.V5.ContinuousProcess
