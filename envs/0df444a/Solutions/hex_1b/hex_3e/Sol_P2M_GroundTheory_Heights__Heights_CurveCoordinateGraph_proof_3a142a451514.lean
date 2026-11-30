-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CurveCoordinateGraph_proof_3a142a451514
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:26.916912+00:00
-- url     : https://prove2.me/submissions/2d843160-33f4-4c89-bcd6-693422fec524

import Mathlib
import Definitions.hex_06.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveCoordinateGraph
import Definitions.hex_1f.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveRegularOffCentre
import Definitions.hex_42.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCurveCoordinateGraph
import Theorems.hex_1f.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_isCoordinateGraphNear_of_chart_38519fe52dbe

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
open MvPolynomial ComplexSets Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace CurveCoordinateGraph
theorem _root_.solution (hR : CurveRegularOffCentre.Statement) : CurveCoordinateGraph.Statement := by
  intro n I q _ hdim
  obtain ⟨N, hN, hNx⟩ := hR n I q hdim
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨ε, hε, fun x hxZ hxb hxq ↦ ?_⟩
  obtain ⟨A, O, V, g, hO, hV, hxV, hg, hAg, hZV⟩ := hNx x ⟨hxZ, hball hxb⟩ hxq
  exact isCoordinateGraphNear_of_chart A O V g hO hV hxV hxZ hg hAg hZV
end CurveCoordinateGraph
end GroundTheory.Heights₂.Heights
