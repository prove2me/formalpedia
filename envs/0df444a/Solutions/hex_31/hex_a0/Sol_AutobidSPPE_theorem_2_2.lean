-- Prove2me | solution 1 for AutobidSPPE.theorem_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:17:55.081268+00:00
-- url     : https://prove2.me/submissions/6536d2fd-a73c-4292-9139-e940e74cc2fa

import Mathlib
import Theorems.hex_18.hex_08.Thm_AutobidSPPE_theorem_2_19
import Theorems.hex_1d.hex_71.Thm_AutobidSPPE_theorem_2_21
import Theorems.hex_da.hex_f5.Thm_AutobidSPPE_lemma_2_17
open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ) :
    0 < theta vhat ρ τ ∧ theta vhat ρ τ < 1 ∧
    ∃ αstar : Fin n → ℝ, IsBayesianSPPE vbar ρ tie αstar ∧
      (∀ β, IsBayesianSPPE vbar ρ tie β → β = αstar) ∧
      ∀ α0 : Fin n → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) →
        Filter.Tendsto (iterate vbar ρ tie τ α0) Filter.atTop (nhds αstar) ∧
        (∀ N : ℕ, 1 ≤ N → ∃ t < N,
          ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 t)‖ ^ 2 ≤
            ((T0 τ : ℝ) + Qres vhat ρ ^ 2 / (1 - theta vhat ρ τ ^ 2)) / N) ∧
        ∀ k : ℕ,
          ‖iterate vbar ρ tie τ α0 (T0 τ + k) - αstar‖ ≤ Perr vhat ρ * theta vhat ρ τ ^ k ∧
          ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 (T0 τ + k))‖ ≤
            Qres vhat ρ * theta vhat ρ τ ^ k := by
  obtain ⟨hθ0, hθ1, -⟩ := lemma_2_17 hn vbar vhat ρ hvbar hρ τ hτ
  refine ⟨hθ0, hθ1, ?_⟩
  have h0 : ∀ i : Fin n, (0 : Fin n → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := fun i => by simp
  obtain ⟨-, -, αstar, hstar, huniq, -⟩ := theorem_2_19 hn vbar vhat ρ hvbar hρ tie τ hτ 0 h0
  refine ⟨αstar, hstar, huniq, fun α0 hα0 => ?_⟩
  obtain ⟨hmin, -, α', h', -, htend⟩ := theorem_2_19 hn vbar vhat ρ hvbar hρ tie τ hτ α0 hα0
  have hα' : α' = αstar := huniq α' h'
  subst hα'
  refine ⟨htend, fun N hN => ?_, fun k => ?_⟩
  · obtain ⟨t, ht, hb⟩ := hmin N hN
    exact ⟨t, ht, by simpa [Cres] using hb⟩
  · have := theorem_2_21 hn vbar vhat ρ hvbar hρ tie τ hτ α0 hα0 α' hstar (T0 τ + k) (by omega)
    simpa using this
