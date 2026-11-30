-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Regular_TruncPsh_proof_d6e40ba6d28d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:38.907182+00:00
-- url     : https://prove2.me/submissions/05136679-b584-42e5-8a00-d459e64d842a

import Mathlib
import Definitions.hex_34.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_StatementsTruncPsh
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_ab.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncPsh
import Theorems.hex_26.hex_20.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_trunc_psh_le_37fb27f3c3b1
import Theorems.hex_c6.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_symm_mem_Yo_ad344fcd4555


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open Metric Filter Topology Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Regular
namespace TruncPsh
theorem _root_.solution : TruncPsh.Statement := by
  intro X _ _ _ D A R
  have hKc : ∀ j, IsCompact (R.chart j '' closure (R.mid j)) := fun j =>
    isClosed_closure.isCompact.image_of_continuousOn
      ((R.chart j).continuousOn.mono (R.closure_mid j))
  have hKt : ∀ j, R.chart j '' closure (R.mid j) ⊆ (R.chart j).target := fun j =>
    image_subset_iff.2 fun x hx => (R.chart j).map_source (R.closure_mid j hx)
  have hε : ∀ j, ∃ ε, 0 < ε ∧
      cthickening ε (R.chart j '' closure (R.mid j)) ⊆ (R.chart j).target := fun j =>
    (hKc j).exists_cthickening_subset_open (R.chart j).open_target (hKt j)
  choose ε hεpos hεsub using hε
  have hM : ∀ j, ∃ M, ∀ y ∈ cthickening (ε j) (R.chart j '' closure (R.mid j)), R.q j y ≤ M := by
    intro j
    obtain ⟨M, hM⟩ := (hKc j).cthickening.bddAbove_image
      ((R.q_smooth j).continuousOn.mono (hεsub j))
    exact ⟨M, fun y hy => hM ⟨y, hy, rfl⟩⟩
  choose M hM using hM
  obtain ⟨δ, hδε, hδ⟩ := ((Filter.eventually_all.2 fun j =>
    (eventually_lt_nhds (hεpos j)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi 0)).exists
  have hVt : ∀ j, thickening (ε j) (R.chart j '' closure (R.mid j)) ⊆ (R.chart j).target :=
    fun j => (thickening_subset_cthickening _ _).trans (hεsub j)
  refine ⟨δ, ∑ k, |M k| + |R.Cph|, hδ, fun j => ⟨_, isOpen_thickening, hVt j,
    fun x hx y hy => ?_, fun K => R.trunc_psh_le j isOpen_thickening (hVt j) ?_ K⟩⟩
  · exact mem_thickening_iff.2 ⟨_, ⟨x, subset_closure hx, rfl⟩,
      (mem_closedBall.1 hy).trans_lt (hδε j)⟩
  · intro y hy
    have h1 : R.q j y ≤ M j := hM j y (thickening_subset_cthickening _ _ hy.1)
    have h2 : R.ph ((R.chart j).symm y) ≤ R.Cph := R.ph_le _ (R.symm_mem_Yo j (hVt j hy.1) hy.2)
    have h3 : |M j| ≤ ∑ k, |M k| :=
      Finset.single_le_sum (f := fun k => |M k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have : R.u j y = R.q j y + R.ph ((R.chart j).symm y) := rfl
    rw [this]
    linarith [le_abs_self (M j), le_abs_self R.Cph]
end TruncPsh
end GroundTheory.Heights₂.Heights.Regular
