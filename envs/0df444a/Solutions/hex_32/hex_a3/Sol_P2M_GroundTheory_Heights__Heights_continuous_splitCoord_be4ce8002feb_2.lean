-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_continuous_splitCoord_be4ce8002feb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:46.000001+00:00
-- url     : https://prove2.me/submissions/a9386d3a-6a82-43b8-8f02-67fd33d53c49

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_ba.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_StatementsPsh
import Definitions.hex_ea.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PshMean
import Definitions.hex_25.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PChartPotentialPsh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Metric Real MCPsh
noncomputable section
theorem solution (n m : ℕ) : Continuous (splitCoord n m) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold splitCoord; first | fun_prop | continuity | measurability | simp_all | aesop)
