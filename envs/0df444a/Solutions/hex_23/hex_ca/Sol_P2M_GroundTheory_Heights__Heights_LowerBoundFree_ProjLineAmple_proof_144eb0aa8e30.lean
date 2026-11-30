-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:48:19.573141+00:00
-- url     : https://prove2.me/submissions/fa7ab7c8-f19a-4174-baf6-a9f4d81983b6

import Mathlib
import Definitions.hex_48.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineDim
import Definitions.hex_dd.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineLaplace
import Definitions.hex_51.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjLineAmple
import Theorems.hex_47.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_geomDeg_eq_degree_e18da97d296f
import Theorems.hex_f2.hex_45.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_eq_bot_of_isArithVar_line_e0c780f27116


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace ProjLineAmple
theorem _root_.solution (hL : LaplacianLogGrowth.Statement) : ProjLineAmple.Statement := by
  intro A hA ha W d hd hW _
  obtain ⟨rfl, rfl⟩ := eq_bot_of_isArithVar_line hd hW
  rw [LineChart.geomDeg_eq_degree hL hA]
  exact_mod_cast ha
end ProjLineAmple
end GroundTheory.Heights₂.Heights.LowerBoundFree
