-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.coordinateRefreshSupply_location
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:41:41.271045+00:00
-- url     : https://prove2.me/submissions/cc2bf900-faa1-4b9a-9d65-ae31e0454419

import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (L : ℕ) (s : SpatialState m) (j : Fin m) :
    (coordinateRefreshSupply L s).location j = s j :=
  rfl
end FD1D.V5.ContinuousProcess
