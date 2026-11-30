-- Prove2me | solution 1 for FoundationsRL.TailBounds.ville_finite_horizon
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:08:48.845052+00:00
-- url     : https://prove2.me/submissions/2c7d24b1-6cbe-40b2-a50f-0080e535064d

import Mathlib
open MeasureTheory ProbabilityTheory

namespace M35

lemma ville_aux {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ) (hM : Supermartingale M ℱ μ)
    (hnn : ∀ n ω, 0 ≤ M n ω) (N : ℕ) (c : ℝ) (hc : 0 < c) (τ : Ω → WithTop ℕ)
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ N)
    (hval : ∀ ω, (∃ n ≤ N, c ≤ M n ω) → c ≤ stoppedValue M τ ω) :
    c * μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ ∫ ω, M 0 ω ∂μ := by
  have hsub := hM.neg
  have h1 := hsub.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
    (fun ω => by first | exact zero_le _ | exact bot_le | (cases h : τ ω <;> simp)) hb
  rw [stoppedValue_const] at h1
  have hint := hsub.integrable_stoppedValue hτ hb
  have e1 : stoppedValue (-M) τ = fun ω => -(stoppedValue M τ ω) := rfl
  rw [e1] at h1 hint
  have hint' : Integrable (fun ω => stoppedValue M τ ω) μ := by
    have := hint.neg; simpa using this
  have h2 : ∫ ω, stoppedValue M τ ω ∂μ ≤ ∫ ω, M 0 ω ∂μ := by
    have : ∫ ω, (-M) 0 ω ∂μ = -∫ ω, M 0 ω ∂μ := by
      simp only [Pi.neg_apply]; exact integral_neg _
    rw [this, integral_neg] at h1
    linarith
  have h3 := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => hnn _ ω) hint' c
  have h4 : μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ μ.real {ω | c ≤ stoppedValue M τ ω} :=
    measureReal_mono fun ω hω => hval ω hω
  calc c * μ.real {ω | ∃ n ≤ N, c ≤ M n ω}
      ≤ c * μ.real {ω | c ≤ stoppedValue M τ ω} := mul_le_mul_of_nonneg_left h4 hc.le
    _ ≤ _ := h3
    _ ≤ _ := h2

/-- Finite-horizon Ville inequality for a nonnegative real supermartingale. -/
lemma ville_finite {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ) (hM : Supermartingale M ℱ μ)
    (hnn : ∀ n ω, 0 ≤ M n ω) (N : ℕ) (c : ℝ) :
    c * μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ ∫ ω, M 0 ω ∂μ := by
  rcases le_or_gt c 0 with hc | hc
  · have : 0 ≤ ∫ ω, M 0 ω ∂μ := integral_nonneg (hnn 0)
    have : c * μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc measureReal_nonneg
    linarith
  have hτ := hM.stronglyAdapted.adapted.isStoppingTime_hittingBtwn
    (n := 0) (n' := N) (s := {y : ℝ | c ≤ y}) measurableSet_Ici
  refine ville_aux μ ℱ M hM hnn N c hc _ hτ ?_ ?_
  · intro ω
    exact WithTop.coe_le_coe.2 (hittingBtwn_le (u := M) (s := {y : ℝ | c ≤ y}) (n := 0) ω)
  · rintro ω ⟨n, hn, hcn⟩
    exact stoppedValue_hittingBtwn_mem (s := {y : ℝ | c ≤ y}) ⟨n, ⟨Nat.zero_le _, hn⟩, hcn⟩

end M35

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ)
    (hM : Supermartingale M ℱ μ) (hnn : ∀ n ω, 0 ≤ M n ω) (N : ℕ) (c : ℝ) :
    c * μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ ∫ ω, M 0 ω ∂μ :=
  M35.ville_finite μ ℱ M hM hnn N c
