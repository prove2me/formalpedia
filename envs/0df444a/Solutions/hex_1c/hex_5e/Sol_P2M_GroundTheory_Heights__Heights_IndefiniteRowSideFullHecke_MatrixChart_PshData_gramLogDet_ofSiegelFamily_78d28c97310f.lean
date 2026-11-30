-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PshData_gramLogDet_ofSiegelFamily_78d28c97310f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:43:09.513632+00:00
-- url     : https://prove2.me/submissions/bb2a60f9-06b7-412b-9c8c-8854714d3fee

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
open Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.PshData
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.PshData
theorem _root_.solution {N g k : ℕ} (S : GroundTheory.Heights₂.Heights.SiegelFamily N g k)
    (x : Fin N → ℂ) :
    gramLogDet (imPart ((ofSiegelFamily S).tau x)) ((ofSiegelFamily S).F x) =
      GroundTheory.Heights₂.Heights.logDetGram ((S.τ x).map Complex.im) (S.f x) := rfl
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.PshData
