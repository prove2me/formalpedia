-- Prove2me | solution 1 for MixedPB.seq_phragmen_equal_split_mixed_pjr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:11:12.68414+00:00
-- url     : https://prove2.me/submissions/1ce7d49e-0c73-4a26-b79b-8d92e18fc66e

import Theorems.hex_3e.hex_72.Thm_MixedPB_seq_phragmen_mixed_pjr_plus_from_supporter_payments
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (P₀ Q : Finset P)
    (hQ : IsSeqPhragmenOutcome I (costSet I P₀ + α * I.budget) (equalSplitPayment I P₀) P₀ Q) :
    ∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
      α * (N'.card : ℝ) * I.budget / (n : ℝ)
        < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p := by
  classical
  set y : P → Fin n → ℝ := fun q i => if q ∈ I.approvals i then I.cost q / ((supporters I q).card : ℝ) else 0
    with hy
  have hy0 : ∀ q i, 0 ≤ y q i := by
    intro q i; simp only [hy]; split_ifs
    · exact div_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)
    · exact le_rfl
  have hyA : ∀ q i, q ∉ I.approvals i → y q i = 0 := by
    intro q i h; simp only [hy, if_neg h]
  have hysum : ∀ q ∈ P₀, ∑ i, y q i = I.cost q := by
    intro q _
    have hcard : (0 : ℝ) < (supporters I q).card := by
      exact_mod_cast (I.support_nonempty q).card_pos
    simp only [hy]
    rw [← Finset.sum_filter]
    change ∑ i ∈ supporters I q, I.cost q / ((supporters I q).card : ℝ) = I.cost q
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hπ : (fun i => ∑ q ∈ P₀, y q i) = equalSplitPayment I P₀ := by
    funext i
    unfold equalSplitPayment
    simp only [hy]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  rw [← hπ] at hQ
  exact seq_phragmen_mixed_pjr_plus_from_supporter_payments I α P₀ Q y hy0 hyA hysum hQ
