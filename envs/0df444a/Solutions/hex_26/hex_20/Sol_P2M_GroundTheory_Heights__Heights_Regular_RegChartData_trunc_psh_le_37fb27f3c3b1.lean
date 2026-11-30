-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Regular_RegChartData_trunc_psh_le_37fb27f3c3b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:40:34.111496+00:00
-- url     : https://prove2.me/submissions/78298f81-ebf5-4710-b9c1-c5f4a0a14ba5

import Mathlib
import Definitions.hex_34.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_StatementsTruncPsh
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_ab.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncPsh
import Theorems.hex_8a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_one_le_log_growth_6e7711f043a7
import Theorems.hex_9b.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_continuousOn_u_a00518a02968
import Theorems.hex_3d.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Regular_isPsh_congr_05465f95f447
import Theorems.hex_ce.hex_92.Thm_P2M_GroundTheory_Heights__Heights_Regular_isPsh_mono_158b3583c42f
import Theorems.hex_2d.hex_b6.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_nebot_diff
import Theorems.hex_de.hex_71.Thm_ReciprocityTheory_AnForm_A_pshExtension_thm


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
open GroundTheory.Heights₂.Heights.Regular.RegChartData
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X} (R : RegChartData A)
namespace GroundTheory.Heights₂.Heights.Regular.RegChartData
theorem _root_.solution (j : Fin R.N) {V : Set (Fin D → ℂ)} (hV : IsOpen V)
    (hVt : V ⊆ (R.chart j).target) {B : ℝ} (hB : ∀ y ∈ V \ coordDiv (R.S j), R.u j y ≤ B)
    (K : ℝ) : IsPsh V (R.trunc K j) ∧ ∀ y ∈ V, R.trunc K j y ≤ max B (-K) := by
  have hcont : ContinuousOn (R.u j) (V \ coordDiv (R.S j)) :=
    (R.continuousOn_u j).mono (sdiff_subset_sdiff_left hVt)
  have hpsh : IsPsh (V \ coordDiv (R.S j)) (R.u j) :=
    isPsh_mono (R.u_psh j) (sdiff_subset_sdiff_left hVt)
  have hbound : ∀ y ∈ V \ coordDiv (R.S j), R.u j y ≤
      |B| * Real.log (Real.exp 1 + ∑ i ∈ R.S j, Real.log ‖y i‖⁻¹) := fun y hy =>
    (hB y hy).trans ((le_abs_self B).trans
      (le_mul_of_one_le_right (abs_nonneg _) (R.one_le_log_growth j (hVt hy.1))))
  have hext := (ReciprocityTheory.AnForm.A.pshExtension_thm D (R.S j) V (R.u j) |B| hV
    (hVt.trans (R.target_subset j)) hcont hpsh hbound).2 K

  have heq : EqOn (limsupExt V (coordDiv (R.S j)) (fun y => max (R.u j y) (-K)))
      (R.trunc K j) V := by
    intro y hy
    simp only [RegChartData.trunc, limsupExt]
    split_ifs with hA
    · congr 1
      rw [nhdsWithin_restrict ((R.chart j).target \ coordDiv (R.S j)) hy hV]
      congr 1
      ext v
      constructor
      · rintro ⟨hv1, hv2⟩; exact ⟨⟨hVt hv1, hv2⟩, hv1⟩
      · rintro ⟨⟨-, hv2⟩, hv1⟩; exact ⟨hv1, hv2⟩
    · rfl
  refine ⟨isPsh_congr heq hext, fun y hy => ?_⟩
  by_cases hA : y ∈ coordDiv (R.S j)
  · simp only [RegChartData.trunc, limsupExt, if_pos hA]
    have := ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.nebot_diff (S := R.S j) (R.chart j).open_target (hVt hy)
    refine limsup_le_of_le (isCoboundedUnder_le_of_le _ fun v => le_max_right (R.u j v) (-K)) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hy), self_mem_nhdsWithin]
      with v hv hvt
    exact max_le_max (hB v ⟨hv, hvt.2⟩) le_rfl
  · simp only [RegChartData.trunc, limsupExt, if_neg hA]
    exact max_le_max (hB y ⟨hy, hA⟩) le_rfl
end GroundTheory.Heights₂.Heights.Regular.RegChartData
