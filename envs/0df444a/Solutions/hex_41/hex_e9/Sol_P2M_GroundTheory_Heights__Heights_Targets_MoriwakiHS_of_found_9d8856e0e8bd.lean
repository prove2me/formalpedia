-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_MoriwakiHS_of_found_9d8856e0e8bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:46:28.708638+00:00
-- url     : https://prove2.me/submissions/bc30fd26-6570-45c2-ad39-0e6379d77752

import Mathlib
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_5c.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountLower
import Definitions.hex_20.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountUpper
import Definitions.hex_5e.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MoriwakiHS
import Theorems.hex_4f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Targets_tendsto_div_of_bounds_3f7671df537c
import Theorems.hex_27.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Targets_eventually_pos_normaliser_424552e76ca0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
namespace MoriwakiHS
theorem _root_.solution (hL : NefCountLower.Statement) (hU : NefCountUpper.Statement) :
    ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiHSStatement := by
  intro K _ ι _ Ω _ y D A P0 II hII har hb hP0 hs hc hnef hgen hht
  exact tendsto_div_of_bounds (h := smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a))
    (c := fun n : ℕ => (n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) (eventually_pos_normaliser D)
    (hL K ι Ω y D A P0 II hII har hb hP0 hs hc hnef hgen hht)
    (hU K ι Ω y D A P0 II hII har hb hP0 hs hc hnef hgen hht)
end MoriwakiHS
end GroundTheory.Heights₂.Heights.Targets
