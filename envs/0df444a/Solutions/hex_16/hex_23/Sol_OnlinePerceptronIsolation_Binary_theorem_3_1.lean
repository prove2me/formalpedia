-- Prove2me | solution 1 for OnlinePerceptronIsolation.Binary.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:18:25.835385+00:00
-- url     : https://prove2.me/submissions/683e70af-7386-484e-b235-7bb1f46a6921

import Theorems.hex_60.hex_ee.Thm_OnlinePerceptronIsolation_Binary_lemma_A_6
import Theorems.hex_e1.hex_59.Thm_OnlinePerceptronIsolation_Binary_theorem_3_6
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open OnlinePerceptronIsolation.Binary

universe u

theorem P1isIsolated_mono {m n : ℕ} (G : Fin m × Fin n → ℝ) (κ h h' : ℝ) (σ : Fin n → ℝ)
    (h0 : 0 ≤ h') (hh : h' ≤ h) (hI : IsIsolated G κ h σ) : IsIsolated G κ h' σ := by
  obtain ⟨h1, h2⟩ := hI
  refine ⟨h1, fun τ => ⟨fun hτ => (h2 τ).1 ⟨hτ.1, hτ.2.trans hh⟩, ?_⟩⟩
  rintro rfl
  refine ⟨h1, ?_⟩
  have : hamming τ τ = 0 := by
    classical
    unfold hamming
    simp
  rw [this]; simpa using h0

theorem P1tendsto_lin_div_log4 :
    Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (Real.log n) ^ 4) atTop atTop := by
  have h0 : Tendsto (fun x : ℝ => (Real.log x) ^ 4 / (1 * x + (-1))) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 4 one_ne_zero
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ 4 / (1 * x + (-1)) := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hl : 0 < Real.log x := Real.log_pos hx
    exact div_pos (pow_pos hl 4) (by linarith)
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 4 / (1 * x + (-1))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, hpos⟩
  have h2 := h1.inv_tendsto_nhdsGT_zero
  have h3 : Tendsto (fun x : ℝ => (x - 1) / (Real.log x) ^ 4) atTop atTop := by
    refine h2.congr' ?_
    filter_upwards with x
    simp only [Pi.inv_apply, inv_div]
    ring_nf
  exact h3.comp tendsto_natCast_atTop_atTop

theorem solution (α κ : ℝ) (hα : 0 < α) (h : ℕ → ℝ)
    (hgrowth : Tendsto (fun n => h n / (Real.log n) ^ 4) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ {Ξ : Type u} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
        (A : Ξ → Fin n → (Fin ⌊α * n⌋₊ × Fin n → ℝ) → ℝ),
        IsRandomizedOnline A → randomSuccess ν A κ (h n) < ε := by
  intro ε hε
  set h' : ℕ → ℝ := fun n => min (h n) ((n : ℝ) - 1) with hh'
  have hgrowth' : Tendsto (fun n => h' n / (Real.log n) ^ 4) atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [tendsto_atTop.1 hgrowth c, tendsto_atTop.1 P1tendsto_lin_div_log4 c]
      with n h1 h2
    simp only [hh']
    rw [← min_div_div_right (by positivity)]
    exact le_min h1 h2
  have hsub' : ∀ᶠ n : ℕ in atTop, h' n < n := by
    filter_upwards with n
    simp only [hh']
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨N1, hN1⟩ := theorem_3_6 α κ hα h' hgrowth' hsub' (ε / 2) (by linarith)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < h n := by
    filter_upwards [tendsto_atTop.1 hgrowth 1, eventually_ge_atTop 2] with n h1 h2
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h2)
    have hl4 : 0 < (Real.log n) ^ 4 := by positivity
    by_contra hneg
    push Not at hneg
    have : h n / (Real.log n) ^ 4 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hl4.le
    linarith
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hpos
  refine ⟨max (max N1 N2) 1, fun n hn Ξ _ ν _ A hA => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hh0 : 0 ≤ h' n := by
    simp only [hh']
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn3
    exact le_min (hN2 n hn2).le (by linarith)
  have hhle : h' n ≤ h n := min_le_left _ _
  have hdet : ∀ B : Fin n → (Fin ⌊α * n⌋₊ × Fin n → ℝ) → ℝ,
      ABPOnline.IsOnlineAlg ⌊α * n⌋₊ n B → detSuccess B κ (h' n) ≤ ε / 2 :=
    fun B hB => (hN1 n hn1 B hB).le
  have hR := lemma_A_6 ⌊α * n⌋₊ n κ (h' n) (ε / 2) hdet ν A hA
  have hG : IsProbabilityMeasure (ABPOnline.gaussMat ⌊α * n⌋₊ n) := by
    unfold ABPOnline.gaussMat; infer_instance
  have hmono : randomSuccess ν A κ (h n) ≤ randomSuccess ν A κ (h' n) := by
    unfold randomSuccess
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro p hp
    exact P1isIsolated_mono _ κ (h n) (h' n) _ hh0 hhle hp
  linarith
