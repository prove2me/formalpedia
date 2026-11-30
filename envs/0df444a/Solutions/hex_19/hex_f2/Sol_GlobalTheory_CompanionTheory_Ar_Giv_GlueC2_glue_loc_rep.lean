-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GlueC2.glue_loc_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:42.211506+00:00
-- url     : https://prove2.me/submissions/1a3fe2e2-e5ad-44d3-941f-967b6431987a

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_92.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit
import Theorems.hex_67.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GlueC2_glue_local_unif
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0c.hex_36.Thm_ReciprocityTheory_AnForm_P_chartBall_mono
import Theorems.hex_db.hex_e3.Thm_ReciprocityTheory_AnForm_P_regMax_dominated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
theorem _root_.solution [T2Space X] (B : FinHolAtlas e X) [Nonempty (Fin B.n)]
    (h2 : ∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target)
    (y₀ : X) (k₀ : Fin B.n) (hk₀ : y₀ ∈ chartBall B k₀ 1) :
    ∃ (W : Set X) (I : Finset (Fin B.n)), IsOpen W ∧ y₀ ∈ W ∧ W ⊆ chartBall B k₀ 1 ∧ k₀ ∈ I ∧
      (∀ j ∈ I, W ⊆ chartBall B j (5 / 4)) ∧
      ∀ (f η : Fin B.n → X → ℝ) (δ Mb : ℝ), 0 < δ → δ ≤ 1 →
        (∀ j, ∀ y ∈ chartBall B j 1, η j y = 0) → (∀ j, ∀ y ∉ chartBall B j (9 / 8), η j y = -1) →
        (∀ j, ∀ y ∈ chartBall B j (5 / 4), |f j y| ≤ Mb) →
        (∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4), |f j y - f k y| ≤ δ) →
        ∀ y ∈ W, ReciprocityTheory.AnForm.A.regMax δ (fun j => glueArg B f η δ Mb j y) =
          ReciprocityTheory.AnForm.A.regMax δ (fun j =>
            if j ∈ I then f j y + 4 * δ * η j y else f k₀ y + 4 * δ * η k₀ y - δ) := by
  classical
  obtain ⟨W, hWo, hyW, hWk, hWin, hWout⟩ := glue_local_unif B h2 y₀ k₀ hk₀
  let I : Finset (Fin B.n) := Finset.univ.filter fun j => y₀ ∈ chartBall B j (5 / 4)
  have hk₀I : k₀ ∈ I := by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    exact chartBall_mono B k₀ (by norm_num) hk₀
  refine ⟨W, I, hWo, hyW, hWk, hk₀I, fun j hj => hWin j (by simpa [I] using hj), ?_⟩
  intro f η δ Mb hδ hδ1 hη0 hη1 hMb hov y hy
  have hy5 : ∀ j ∈ I, y ∈ chartBall B j (5 / 4) := fun j hj => hWin j (by simpa [I] using hj) hy
  rw [regMax_dominated (Fin B.n) δ _ k₀ I hδ hk₀I (fun j hj =>
    hWout f η δ Mb hδ.le hδ1 hη0 hη1 hMb hov j (by simpa [I] using hj) y hy)]
  congr 1
  funext j
  have hk5 := hy5 k₀ hk₀I
  by_cases hj : j ∈ I
  · simp [hj, glueArg, hy5 j hj]
  · simp [hj, glueArg, hk5]
end GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
