-- Prove2me | solution 1 for AutobidInapprox.incumbent_item_payment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:46:46.155765+00:00
-- url     : https://prove2.me/submissions/732ea494-f1f3-4c8a-a6ae-6969523fa7cf

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (m : N → ℝ) (i : N) (j : S) (x : ℝ) (hx : 0 ≤ x) (htop : 0 < x → I.IsTopBid m i j)
    (hm0 : 0 ≤ m i) (hmM : m i ≤ I.M) (hv : 0 ≤ I.val i j) :
    x * I.highestOther m i j ≤ x * I.bid m i j ∧
      (∀ ε : ℝ, 0 < I.M → I.val i j = (1 + ε) / I.M → x * I.highestOther m i j ≤ (1 + ε) * x) := by
  have h1 : x * I.highestOther m i j ≤ x * I.bid m i j := by
    rcases hx.lt_or_eq with hpos | h0
    · apply mul_le_mul_of_nonneg_left _ hx
      have ht := htop hpos
      have hb : 0 ≤ I.bid m i j := by unfold Instance.bid; positivity
      exact (Finset.fold_max_le _).2 ⟨hb, fun i' _ => ht i'⟩
    · rw [← h0]; simp
  refine ⟨h1, fun ε hM hve => ?_⟩
  have hb : I.bid m i j ≤ 1 + ε := by
    unfold Instance.bid
    rw [hve]
    have : m i * ((1 + ε) / I.M) ≤ I.M * ((1 + ε) / I.M) :=
      mul_le_mul_of_nonneg_right hmM (by rw [← hve]; exact hv)
    rw [mul_div_cancel₀ _ hM.ne'] at this
    exact this
  calc x * I.highestOther m i j ≤ x * I.bid m i j := h1
    _ ≤ x * (1 + ε) := mul_le_mul_of_nonneg_left hb hx
    _ = (1 + ε) * x := mul_comm _ _
