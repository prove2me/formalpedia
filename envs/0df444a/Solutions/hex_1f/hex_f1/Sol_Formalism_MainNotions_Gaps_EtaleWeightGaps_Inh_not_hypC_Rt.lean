-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.not_hypC_Rt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:35.028485+00:00
-- url     : https://prove2.me/submissions/c982b786-b951-41ae-8060-cd7dbaef2212

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_41.hex_2a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_not_hypC_of_le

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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution (s : ℕ) (hR : D.R = Formalism.MainNotions.Inhab.Rt s) {large₂ : SizeData₂ D} {X : PJ D B P j} {H : KHyp}
    {C2 A2 CR CT : ℝ} {S : Scal B} {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ} {h0 : ℝ}
    {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ} : ¬ HypC large₂ X H C2 A2 CR 0 CT S ka wL wF T nP nW h0 nus := by
  apply not_hypC_of_le
  have h1 : D.R.f = 8 := by rw [hR]; rfl
  have h2 : D.R.r = 9 := by rw [hR]; rfl
  rw [h1, h2]; norm_num
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
