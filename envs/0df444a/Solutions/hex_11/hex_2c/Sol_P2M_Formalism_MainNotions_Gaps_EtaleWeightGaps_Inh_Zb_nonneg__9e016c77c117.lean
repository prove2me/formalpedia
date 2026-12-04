-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_Zb_nonneg__9e016c77c117
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:03:13.11382+00:00
-- url     : https://prove2.me/submissions/d44d7cba-4f43-433d-87ff-0cde57006967

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_ce.hex_1d.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_L_nonneg__67505957861e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution (large₂ : SizeData₂ D) : 0 ≤ Zb D large₂ := by
  unfold Zb; have := L_nonneg' large₂; positivity
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
