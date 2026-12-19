-- Prove2me | solution 1 for AutobidInapprox.ratio_ge_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:40:40.281366+00:00
-- url     : https://prove2.me/submissions/0e06a704-d2bb-47f4-a3f0-50007b3c6d14

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) (t : ℕ)
    (hp : 0 ≤ I.cumPayment m x i t) :
    1 ≤ I.ratio m x i t ↔
      0 < I.cumValue x i t ∧
        0 ≤ ∑ τ ∈ Finset.Icc 1 t, ∑ j, (x τ i j * I.val i j - x τ i j * I.highestOther (m τ) i j) := by
  have hs : ∑ τ ∈ Finset.Icc 1 t, ∑ j, (x τ i j * I.val i j - x τ i j * I.highestOther (m τ) i j) =
      I.cumValue x i t - I.cumPayment m x i t := by
    unfold Instance.cumValue Instance.cumPayment
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_sub_distrib _ _
  rw [hs, sub_nonneg]
  unfold Instance.ratio
  set cv := I.cumValue x i t
  set cp := I.cumPayment m x i t
  rcases hp.lt_or_eq with hcp | hcp
  · rw [← ENNReal.ofReal_div_of_pos hcp, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff' , le_div_iff₀ hcp, one_mul]
    constructor
    · rintro (h | h)
      · exact ⟨lt_of_lt_of_le hcp h, h⟩
      · norm_num at h
    · rintro ⟨-, h⟩; exact Or.inl h
  · rw [← hcp, ENNReal.ofReal_zero]
    constructor
    · intro h
      by_contra hc
      have hle : cv ≤ 0 := by
        by_contra h'
        exact hc ⟨lt_of_not_ge h', (lt_of_not_ge h').le⟩
      have hcv : ENNReal.ofReal cv = 0 := ENNReal.ofReal_of_nonpos hle
      rw [hcv, ENNReal.zero_div] at h
      exact absurd h (by norm_num)
    · rintro ⟨h, -⟩
      rw [ENNReal.div_zero (by simpa using h)]
      exact le_top
