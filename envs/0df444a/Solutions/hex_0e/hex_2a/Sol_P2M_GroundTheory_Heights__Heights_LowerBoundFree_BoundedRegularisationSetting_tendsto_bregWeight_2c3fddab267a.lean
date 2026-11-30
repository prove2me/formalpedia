-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_tendsto_bregWeight_2c3fddab267a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:29:20.366926+00:00
-- url     : https://prove2.me/submissions/6d4abd9f-e674-4997-8f4d-4c53fc4dbe96

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_8a.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsCompactImageClosureMid
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Theorems.hex_d3.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_tendsto_phReg_1fb8f47c740c
import Theorems.hex_64.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_le_regularised_bd2e1f68334c
import Theorems.hex_0e.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_regularised_le_204ac297beae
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
    (hS : S.IsTied) (x : M.Xc) :
    Tendsto (fun t => S.bregWeight t x) (𝓝[>] 0) (𝓝 (S.B.ph x)) := by
  obtain ⟨δ, hδ, hmarg⟩ := S.B.toPotentialCharts.exists_margin
  have hδ' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ := Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun t ht => ht.2
  rw [tendsto_order]
  refine ⟨fun a' ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hδ'] with t ht htδ
    have ht' : 0 < t := ht
    exact ha.trans_le (boundedPsh_le_regularised S.B S.ρ S.cutoff hmarg ht' htδ.le
      (lt_of_lt_of_le ht' (S.e1_ge t ht')) x)
  · have hdpos : 0 < (b - S.B.ph x) / 2 := by linarith
    have hJ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, x ∈ S.B.mid j →
        S.B.phReg S.ρ t j x ≤ S.B.ph x + (b - S.B.ph x) / 2 := by
      rw [eventually_all]
      intro j
      by_cases hx : x ∈ S.B.mid j
      · filter_upwards [(boundedPsh_tendsto_phReg S.B S.ρ j hx).eventually
          (eventually_le_nhds (by linarith : S.B.ph x < S.B.ph x + (b - S.B.ph x) / 2))] with t ht _
        exact ht
      · exact Eventually.of_forall fun _ h => absurd h hx
    have hE : ∀ᶠ t in 𝓝[>] (0 : ℝ), S.e1 t < (b - S.B.ph x) / 2 :=
      hS.e1_tendsto_zero.eventually (eventually_lt_nhds hdpos)
    filter_upwards [self_mem_nhdsWithin, hJ, hE] with t ht hJt hEt
    have ht' : 0 < t := ht
    have := boundedPsh_regularised_le S.B S.ρ S.cutoff (lt_of_lt_of_le ht' (S.e1_ge t ht')) x _ hJt
    show S.B.regularised S.ρ t (S.e1 t) S.η x < b
    linarith
end BoundedRegularisationSetting
end GroundTheory.Heights₂.Heights.LowerBoundFree
