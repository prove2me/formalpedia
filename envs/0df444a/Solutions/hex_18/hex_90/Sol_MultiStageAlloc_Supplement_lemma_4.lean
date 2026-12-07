-- Prove2me | solution 1 for MultiStageAlloc.Supplement.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:10:30.542483+00:00
-- url     : https://prove2.me/submissions/c4e3317f-9570-4542-b066-639645778162

import Mathlib
import Definitions.hex_6c.hex_17.Def_MultiStageAlloc_Supplement_LPDK

open MultiStageAlloc
open MultiStageAlloc.Supplement

/-- **Lemma 4 (Low and High Prices of the Last Stage).** Feng & Niazadeh, *Batching and Optimal
Multi-stage Bipartite Allocations*, arXiv:2211.16581v1, p.29. Let `(λ, θ, µ, π)` be an optimal
solution of the dual program (LP-D_K) for the last-stage state `η = η^(K-1)`. For every advertiser
`j` and `τ ∈ [T]`:
* (Low Prices of Last Stage) if `ŵ_τ ≤ θ_j` then `η_{j,τ} π_{j,τ} = 0`;
* (High Prices of Last Stage) if `ŵ_τ > θ_j` then `η_{j,τ} (ŵ_τ - π_{j,τ}) = η_{j,τ} θ_j`.

**Formalization Note.** The state `η` is an arbitrary real vector; the state `η^(K-1)` of a run of
Algorithm 2 is a special case. -/
theorem solution {U C V : Type*} [Fintype U] [Fintype C] [Fintype V] {K : ℕ}
    (I : MCAInstance U C V K) (η : V → ℕ → ℝ)
    (lam : U → ℝ) (θ : V → ℝ) (μ : U → C → V → ℝ) (π : V → ℕ → ℝ)
    (hopt : IsLPDKOptimal I η lam θ μ π) :
    ∀ j τ, τ ∈ Finset.Icc 1 I.T →
      (I.wgrid τ ≤ θ j → η j τ * π j τ = 0) ∧
      (θ j < I.wgrid τ → η j τ * (I.wgrid τ - π j τ) = η j τ * θ j) := by
        classical
        intro j τ hτ
        obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hmin⟩ := hopt
        have key : ∀ p : ℝ, 0 ≤ p → I.wgrid τ ≤ θ j + p → η j τ * π j τ ≤ η j τ * p := by
          intro p hp hpw
          let π' : V → ℕ → ℝ := fun j' τ' => π j' τ' + (if j' = j ∧ τ' = τ then p - π j τ else 0)
          have hfeas : LPDKFeasible I lam θ μ π' := by
            refine ⟨h1, h2, h3, ?_, h5, ?_, h7⟩
            · intro j' τ'
              simp only [π']
              split_ifs with h
              · obtain ⟨rfl, rfl⟩ := h; linarith
              · linarith [h4 j' τ']
            · intro j' τ' hτ'
              simp only [π']
              split_ifs with h
              · obtain ⟨rfl, rfl⟩ := h; linarith
              · linarith [h6 j' τ' hτ']
          have hle := hmin lam θ μ π' hfeas
          have hcalc : lpdkObj I η lam θ π' = lpdkObj I η lam θ π + η j τ * (p - π j τ) := by
            unfold lpdkObj
            have : ∀ j' τ', η j' τ' * (I.wgrid τ' - π' j' τ') =
                η j' τ' * (I.wgrid τ' - π j' τ') - (if j' = j then (if τ' = τ then η j τ * (p - π j τ) else 0) else 0) := by
              intro j' τ'
              simp only [π']
              by_cases hj : j' = j
              · by_cases ht : τ' = τ
                · subst hj; subst ht; simp; ring
                · simp [hj, ht]
              · simp [hj]
            simp only [this, Finset.sum_sub_distrib]
            have hs : (∑ x : V, ∑ x_1 ∈ Finset.Icc 1 I.T,
                (if x = j then (if x_1 = τ then η j τ * (p - π j τ) else 0) else 0)) = η j τ * (p - π j τ) := by
              rw [Finset.sum_eq_single j]
              · simp [hτ]
              · intro b _ hb; simp [hb]
              · intro h; exact absurd (Finset.mem_univ j) h
            rw [hs]
            ring
          linarith
        have hη : 0 ≤ η j τ := by
          have := key (π j τ + 1) (by linarith [h4 j τ]) (by linarith [h6 j τ hτ])
          nlinarith
        constructor
        · intro hw
          have := key 0 le_rfl (by linarith)
          have : 0 ≤ η j τ * π j τ := mul_nonneg hη (h4 j τ)
          nlinarith
        · intro hw
          have hk := key (I.wgrid τ - θ j) (by linarith) (by linarith)
          have : η j τ * (I.wgrid τ - θ j) ≤ η j τ * π j τ :=
            mul_le_mul_of_nonneg_left (by linarith [h6 j τ hτ]) hη
          nlinarith
