-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_bregWeight_bounds_c90046cb5c90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:15:05.128134+00:00
-- url     : https://prove2.me/submissions/020befec-86c2-4e43-a48c-8ce8f664adb7

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_8a.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsCompactImageClosureMid
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Theorems.hex_d5.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_ball_subset_626eab9df805
import Theorems.hex_04.hex_58.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_phReg_le_05102adc0014
import Theorems.hex_64.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_le_regularised_bd2e1f68334c
import Theorems.hex_0e.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_regularised_le_204ac297beae
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_c9.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_proof_73a4e2c90db9
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8
import Theorems.hex_7c.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_exists_bound_q_d6a91a56a3ee
import Theorems.hex_f3.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_exists_margin_d7498302d171
import Theorems.hex_b3.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Regular_continuous_of_atlasSmooth_9b3e9dc0f791
import Theorems.hex_7a.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Regular_regMax_bounds_7e37d99f8d7b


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (Mollifier tmax shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.Regular (BoundedPshData RegChartData PotentialCharts regMax_bounds
  continuous_of_atlasSmooth)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P : Ideal (MRing ι)} {d : ℕ} {M : CxModel P d} {Xo : Set ((Σ k, ι k) → ℂ)}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace BoundedRegularisationSetting
theorem _root_.solution {a : K → ℤ} {w : ((Σ k, ι k) → ℂ) → ℝ} (S : BoundedRegularisationSetting M Xo a w)
    (hS : S.IsTied) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ x, |S.bregWeight t x| ≤ C) ∧ Continuous (S.bregWeight t) := by
  obtain ⟨δ, hδ, hmarg⟩ := S.B.toPotentialCharts.exists_margin
  obtain ⟨Q, hQ⟩ := S.B.toPotentialCharts.exists_bound_q hmarg
  obtain ⟨Cb, hCb⟩ := S.B.bdd
  refine ⟨|2 * Q + Cb + 1| + |Cb|, ?_⟩
  have hδ' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ := Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun t ht => ht.2
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), S.e1 t < 1 := hS.e1_tendsto_zero.eventually (eventually_lt_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, hδ', he, hS.compare] with t ht htδ he1 hcmp
  have ht' : 0 < t := ht
  have hε : 0 < S.e1 t := lt_of_lt_of_le ht' (S.e1_ge t ht')
  refine ⟨fun x => ?_, ?_⟩
  · have e1 := boundedPsh_le_regularised S.B S.ρ S.cutoff hmarg ht' htδ.le hε x
    have e2 := boundedPsh_regularised_le S.B S.ρ S.cutoff hε x (2 * Q + Cb)
      (fun j hj => boundedPsh_phReg_le S.B S.ρ hmarg hQ hCb ht' htδ.le j hj)
    have e3 := hCb x
    have e4 := neg_abs_le (S.B.ph x)
    have e5 := le_abs_self (2 * Q + Cb + 1)
    have e6 := le_abs_self Cb
    have e7 := abs_nonneg (2 * Q + Cb + 1)
    have e8 := abs_nonneg Cb
    show |S.B.regularised S.ρ t (S.e1 t) S.η x| ≤ _
    rw [abs_le]
    constructor <;> linarith
  · have hball : ∀ j, ∀ x ∈ closure (S.B.mid j), closedBall (S.B.chart j x) t ⊆ (S.B.chart j).target :=
      fun j x hx => (boundedPsh_ball_subset S.B htδ.le j hx).trans (hmarg j)
    exact continuous_of_atlasSmooth (GroundTheory.Heights₂.Heights.Regular.BoundedGlue.proof M.Xc d M.atlas S.B S.ρ S.η
      S.Cη t (S.e1 t) S.cutoff ht' hε hball hcmp).1
end BoundedRegularisationSetting
end GroundTheory.Heights₂.Heights.LowerBoundFree
