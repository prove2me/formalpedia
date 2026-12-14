-- Prove2me | solution 1 for QRandSelfRed.corollary_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:31:51.406075+00:00
-- url     : https://prove2.me/submissions/28e5d6a8-5391-49d2-b080-cfd3d38c783b

import Definitions.hex_d9.hex_ea.Def_QRandSelfRed_BR

open QRandSelfRed

open Matrix

/-- **Corollary 3.2** (arXiv:2609.39823v1, Corollary 3.2, p. 13). "For the subspace `V` of
Lemma 3.1, every `v ∈ V` satisfies `Pr[BR(v) = Mv] ≥ ε^{2t+1}`."

Stated for every subspace `V` with the sampling property that Lemma 3.1 asserts of its subspace
(`BRSampling`: for every `v ∈ V` a uniform BR trial `(a_1..a_t, b_1..b_{t−1})` with derived
`b_t` has all `2t` points in the good set `{z : 𝒪(z) = Mz}` with probability `≥ ε^{2t+1}`).
The probability is over the uniform trial `(a, b)`; `BR(v) = Σ_i 𝒪(a_i) − Σ_i 𝒪(b_i)`. -/
theorem solution {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (t : ℕ) (ht : 1 ≤ t) (V : Submodule 𝔽 (Fin n → 𝔽))
    (hV : BRSampling M O ε t V) :
    ∀ v ∈ V,
      unifProb (fun ab : (Fin t → Fin n → 𝔽) × (Fin (t - 1) → Fin n → 𝔽) =>
        brSample O ab.1 ab.2 v = M *ᵥ v) ≥ ε ^ (2 * t + 1) := by
  intro v hv
  refine le_trans (hV v hv) ?_
  unfold unifProb
  apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun ab hab => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    obtain ⟨ha, hb, hl⟩ := hab
    have ha' : ∀ i, O (ab.1 i) = M *ᵥ ab.1 i := ha
    have hb' : ∀ i, O (ab.2 i) = M *ᵥ ab.2 i := hb
    have hl' : O (brLast ab.1 ab.2 v) = M *ᵥ brLast ab.1 ab.2 v := hl
    have e1 : ∑ i, O (ab.1 i) = M *ᵥ ∑ i, ab.1 i := by
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl (fun i _ => ha' i)
    have e2 : ∑ i, O (ab.2 i) = M *ᵥ ∑ i, ab.2 i := by
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl (fun i _ => hb' i)
    unfold brSample
    rw [e1, e2, hl', ← Matrix.mulVec_add, ← Matrix.mulVec_sub]
    congr 1
    unfold brLast
    abel)
