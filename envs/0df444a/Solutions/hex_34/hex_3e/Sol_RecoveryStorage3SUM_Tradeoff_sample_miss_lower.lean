-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_miss_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:04.600264+00:00
-- url     : https://prove2.me/submissions/05d77042-5329-473f-91ff-07d79cd7bbb9

import Theorems.hex_1c.hex_e5.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_law
import Theorems.hex_12.hex_56.Thm_RecoveryStorage3SUM_Tradeoff_miss_prob_union

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m : ℕ)
    (hm : m + W.card ≤ U.card) :
    1 - (m : ℝ) * W.card / ((U.card : ℝ) - m + 1) ≤
      (((U.powersetCard m).filter (fun R => R ∩ W = ∅)).card : ℝ) / (U.card.choose m : ℝ) := by
  have hlaw := sample_hits_law U W hW m 0 (Nat.zero_le m)
  have hfil : (U.powersetCard m).filter (fun R => R ∩ W = ∅) =
      (U.powersetCard m).filter (fun R => (R ∩ W).card = 0) := by
    ext R; simp only [Finset.mem_filter, Finset.card_eq_zero]
  rw [hfil, hlaw, Nat.choose_zero_right, one_mul, Nat.sub_zero]
  have hwU : W.card ≤ U.card := Finset.card_le_card hW
  have hu := miss_prob_union U.card (U.card - W.card) m (Nat.sub_le _ _) (by omega)
  have hcast : ((U.card - W.card : ℕ) : ℝ) = (U.card : ℝ) - W.card := by
    rw [Nat.cast_sub hwU]
  rw [hcast] at hu
  have : (U.card : ℝ) - ((U.card : ℝ) - W.card) = W.card := by ring
  rw [this] at hu
  exact hu
