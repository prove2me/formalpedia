-- Prove2me | solution 1 for PositivityTheory.Pf1.MbRank.ShiftSectionsRankUpper.of_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:56:52.15849+00:00
-- url     : https://prove2.me/submissions/38807330-18f3-4097-8e1f-5e643f14aa03

import Mathlib
import Definitions.hex_5c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftVolumeBound
import Definitions.hex_4c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionSeparation
import Definitions.hex_a3.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSeparatedSmallCount
import Definitions.hex_4b.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionsRank
import Definitions.hex_a2.hex_e2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_Development

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.MbRank
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace PositivityTheory.Pf1.MbRank
namespace ShiftSectionsRankUpper
theorem _root_.solution (h : ShiftSectionsRankB.Statement) : ShiftSectionsRankUpper.Statement := by
  intro K _ ι _ Ω _ y D A P0 hV hB hP0 hs q hq ε hε
  have hr := h K ι Ω y D A P0 hV hB hP0 hs q hq
  filter_upwards [hr.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)), eventually_ge_atTop 1] with n hn hn1
  have hx : 0 < (n : ℝ) ^ D / (D.factorial : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    positivity
  exact ((div_lt_iff₀ hx).1 hn).le
end ShiftSectionsRankUpper
end PositivityTheory.Pf1.MbRank
