-- Prove2me | solution 1 for MixedPB.mes_never_selects_unaffordable_project
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:41:12.129428+00:00
-- url     : https://prove2.me/submissions/28dfbde3-58c7-4915-b88e-f6e6ece251b8

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

namespace MixedPB.Unafford

open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem run_inv (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (q : P) :
    ∀ s u : MESState n P, MESRun I μ s u → (∀ i, 0 ≤ s.remaining i) → q ∉ s.chosen →
      SupporterFunds I s q < I.cost q → q ∉ u.chosen := by
  intro s u h
  induction h with
  | refl s => intro _ hq _; exact hq
  | step s t u p ρ hsel ht _ ih =>
    intro hnn hq hf
    subst ht
    have hpq : p ≠ q := by
      rintro rfl
      have := hsel.1.2
      linarith
    have hρ : 0 ≤ ρ := hsel.2.1.1.1
    apply ih
    · intro i
      simp only [mesNext]
      split_ifs
      · linarith [min_le_left (s.remaining i) (ρ * μ p)]
      · exact hnn i
    · simp only [mesNext, Finset.mem_insert, not_or]; exact ⟨fun h => hpq h.symm, hq⟩
    · refine lt_of_le_of_lt ?_ hf
      unfold SupporterFunds
      apply Finset.sum_le_sum
      intro i _
      simp only [mesNext]
      split_ifs
      · have := le_min (hnn i) (mul_nonneg hρ (hμ p))
        linarith
      · exact le_rfl

end MixedPB.Unafford

open MixedPB MixedPB.Unafford in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p)
    (pre Pstar : Finset P) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hmes : IsMESOutcome I μ pre b Pstar) (q : P) (hq : q ∉ pre)
    (hfunds : ∑ i ∈ supporters I q, b i < I.cost q) :
    q ∉ Pstar ∧
      ∀ (i : Fin n) (β : ℝ), q ∈ I.approvals i →
        costSatisfaction I i Pstar + I.cost q ≤ β * I.budget / (n : ℝ) →
        ¬ EJRPlus I β Pstar := by
  obtain ⟨u, hrun, _, hch⟩ := hmes
  have hnot : q ∉ Pstar := by
    rw [← hch]
    exact run_inv I μ hμ q _ _ hrun hb hq hfunds
  refine ⟨hnot, ?_⟩
  intro i β hqi hle hejr
  obtain ⟨j, hj, hlt⟩ := hejr {i} (Finset.singleton_nonempty i) q (by
    rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, ?_⟩, hnot⟩
    intro k hk; rw [Finset.mem_singleton] at hk; subst hk; exact hqi)
  rw [Finset.mem_singleton] at hj
  subst hj
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hlt
  linarith
