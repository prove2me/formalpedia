-- Prove2me | solution 1 for MixedPB.classical_ejr_implies_pjr_implies_jr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:48:25.116261+00:00
-- url     : https://prove2.me/submissions/bac5d40d-b732-444c-9ed1-3d0c697fe11b

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
set_option autoImplicit false
open MixedPB Finset

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P)
    (W : Finset P) :
    ((∀ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) * n ≤ N'.card * I.budget →
        ℓ ≤ (commonApproved I N').card → ∃ i ∈ N', ℓ ≤ (I.approvals i ∩ W).card) →
      (∀ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) * n ≤ N'.card * I.budget →
        ℓ ≤ (commonApproved I N').card →
          ℓ ≤ (W.filter fun q => ∃ i ∈ N', q ∈ I.approvals i).card)) ∧
    ((∀ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) * n ≤ N'.card * I.budget →
        ℓ ≤ (commonApproved I N').card →
          ℓ ≤ (W.filter fun q => ∃ i ∈ N', q ∈ I.approvals i).card) →
      (∀ N' : Finset (Fin n), (n : ℝ) ≤ N'.card * I.budget →
        (commonApproved I N').Nonempty → ∃ i ∈ N', (I.approvals i ∩ W).Nonempty)) := by
  refine ⟨?_, ?_⟩
  · intro hE N' ℓ hℓ hN hc
    obtain ⟨i, hi, hle⟩ := hE N' ℓ hℓ hN hc
    refine hle.trans (card_le_card ?_)
    intro q hq
    rw [mem_inter] at hq
    rw [mem_filter]
    exact ⟨hq.2, i, hi, hq.1⟩
  · intro hP N' hN hc
    have h1 := hP N' 1 le_rfl (by simpa using hN) (by
      rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← not_nonempty_iff_eq_empty, not_not]
      exact hc)
    obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (W.filter fun q => ∃ i ∈ N', q ∈ I.approvals i).card)
    rw [mem_filter] at hq
    obtain ⟨i, hi, hqi⟩ := hq.2
    exact ⟨i, hi, q, mem_inter.mpr ⟨hqi, hq.1⟩⟩
