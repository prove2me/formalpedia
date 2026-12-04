-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_log_qq_le__b28b4e077c62
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:59:04.02715+00:00
-- url     : https://prove2.me/submissions/6c95b309-a915-497b-840e-96240aecac58

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_6e.hex_53.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_qq_pos__6c286344c542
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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution (D : D7) : 0 ≤ Real.log (qq D : ℝ) ∧ Real.log (qq D : ℝ) ≤ lamStar D := by
  have hg : ∀ i, (1 : ℝ) ≤ D.host.g i := fun i => by exact_mod_cast (D.host.g_prime i).one_lt.le
  have hq1 : (1 : ℝ) ≤ (qq D : ℝ) := by exact_mod_cast qq_pos' D
  have hq0 : (qq D : ℝ) ≤ D.host.g 0 := by exact_mod_cast (min_le_left _ _ : qq D ≤ D.host.g 0)
  have hle : (qq D : ℝ) ≤ (D.host.g 0 : ℝ) * D.host.g 1 := by nlinarith [hg 0, hg 1]
  have hq : (1 : ℝ) ≤ D.host.q := by exact_mod_cast D.host.hyp.1.one_lt.le
  have hd : (1 : ℝ) ≤ D.host.d := by exact_mod_cast D.host.hyp.2.1.one_lt.le
  have hf : (2 : ℝ) ≤ D.R.f := by
    have : 1 ≤ D.R.n := D.R.toFrame.ord_pos
    have : 2 ≤ D.R.f := by unfold Ranks.f; omega
    exact_mod_cast this
  have ha : (1 : ℝ) ≤ ((D.R.f : ℝ) / 2) ^ 2 := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ 4 * ((D.R.f : ℝ) / 2) ^ 2 * D.host.q * D.host.d :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hq) hd
  have h3 := Real.log_le_log (by linarith) hle
  have h4 := Real.log_nonneg h2
  unfold lamStar
  exact ⟨Real.log_nonneg hq1, by linarith⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
