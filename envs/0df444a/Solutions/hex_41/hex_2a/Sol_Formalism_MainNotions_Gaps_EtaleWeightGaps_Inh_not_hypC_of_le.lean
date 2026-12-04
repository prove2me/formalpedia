-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.not_hypC_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:34:55.311133+00:00
-- url     : https://prove2.me/submissions/fd607091-c7e8-45c4-9bcc-eb9965bcffce

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_79.hex_88.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_hypC_large
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {large₂ : SizeData₂ D} {X : PJ D B P j} {H : KHyp} {C2 A2 CR CT : ℝ} {S : Scal B}
    {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ} {h0 : ℝ} {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ}
    (hfr : (D.R.f : ℝ) * D.R.r ≤ 72) : ¬ HypC large₂ X H C2 A2 CR 0 CT S ka wL wF T nP nW h0 nus := by
  intro h
  obtain ⟨hx, hZ⟩ := hypC_large h
  have hx1 : 1 ≤ large₂.sc.x := large₂.sc.one_lt_alt.le
  have he : large₂.sc.eps ≤ 1 := by linarith [large₂.sc.eps_lt]
  have hxe : large₂.sc.x ^ large₂.sc.eps ≤ large₂.sc.x := by
    calc large₂.sc.x ^ large₂.sc.eps ≤ large₂.sc.x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 he
      _ = large₂.sc.x := Real.rpow_one _
  have hfr0 : 0 ≤ (D.R.f : ℝ) * D.R.r := by positivity
  have : (D.R.f : ℝ) * D.R.r * large₂.sc.x ^ large₂.sc.eps ≤ 72 * 72 := by
    calc (D.R.f : ℝ) * D.R.r * large₂.sc.x ^ large₂.sc.eps ≤ 72 * large₂.sc.x :=
          mul_le_mul hfr hxe (by positivity) (by norm_num)
      _ ≤ 72 * 72 := by linarith
  norm_num at hZ
  linarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
