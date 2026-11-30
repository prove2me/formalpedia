-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_oscChartPot_eq_3718cb62f3b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:28.684636+00:00
-- url     : https://prove2.me/submissions/45d1d111-a002-43fe-aa93-5846bc1d862f

import Mathlib
import Definitions.hex_90.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscLineDensity
import Definitions.hex_66.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_a8.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_POscLineDensity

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
open InnerProductSpace Laplacian ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity
theorem _root_.solution (x : ℂ) : OscLine.oscChartPot x =
    Real.log (Real.sqrt (Real.exp (2 * Taut.oscW x)) /
      Real.sqrt (1 + Real.exp (2 * Taut.oscW x) * ‖x‖ ^ 2)) := by
  simp [OscLine.oscChartPot, OscLine.oscMuNorm, OscLine.oscRho]
end GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity
