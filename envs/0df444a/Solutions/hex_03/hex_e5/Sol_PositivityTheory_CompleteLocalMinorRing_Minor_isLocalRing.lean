-- Prove2me | solution 1 for PositivityTheory.CompleteLocalMinorRing.Minor.isLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:27:35.583169+00:00
-- url     : https://prove2.me/submissions/2279d29a-b9ff-4a77-9ce4-38534364d6e7

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
import Theorems.hex_05.hex_71.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_isUnit_iff_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.CompleteLocalMinorRing PositivityTheory.CompleteLocalMinorRing.Minor
open PowerSeries GlobalTheory.BK Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
variable (O K)
include K
namespace PositivityTheory.CompleteLocalMinorRing.Minor
theorem _root_.solution : IsLocalRing O := by
  have : Nontrivial O := (algebraMap O K).domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  rw [isUnit_iff_norm (K := K), isUnit_iff_norm (K := K)]
  by_contra h
  push Not at h
  have h1 := lt_of_le_of_ne (norm_algebraMap_le (K := K) x) h.1
  have h2 := lt_of_le_of_ne (norm_algebraMap_le (K := K) (1 - x)) h.2
  have h3 := IsUltrametricDist.norm_add_le_max (algebraMap O K x) (algebraMap O K (1 - x))
  rw [← map_add, add_sub_cancel, map_one, norm_one] at h3
  exact absurd (h3.trans_lt (max_lt h1 h2)) (lt_irrefl _)
end PositivityTheory.CompleteLocalMinorRing.Minor
