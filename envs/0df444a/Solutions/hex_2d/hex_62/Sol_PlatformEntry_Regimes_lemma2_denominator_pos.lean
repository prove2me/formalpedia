-- Prove2me | solution 1 for PlatformEntry.Regimes.lemma2_denominator_pos
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:47.204036+00:00
-- url     : https://prove2.me/submissions/24cb7cf2-aacb-466d-b4d8-94d7c427883b

import Mathlib
import Definitions.hex_1c.hex_ab.Def_PlatformEntry_Regimes_Model

open PlatformEntry.Regimes

theorem solution (δ f β : ℝ) (hbox : InBox δ f β) (h5 : cond5 δ f β) :
    0 < D δ f β ∧ 0 < ePNum δ f β := by
  obtain ⟨hd, hd1, hf, hf1, hb, hb1⟩ := hbox
  have hb2 : β ^ 2 ≤ 1 := pow_le_one₀ hb hb1
  have hA : 0 < 4 - β ^ 2 * f := by
    linarith only [hf1, mul_le_of_le_one_left hf hb2]
  have hB : 0 < 2 - β * (1 + f) := by
    linarith only [hf1, mul_le_of_le_one_left (show 0 ≤ 1 + f by positivity) hb1]
  -- The numerator interpolates between its two positive endpoint values in δ.
  have hE : 0 < ePNum δ f β := by
    have h1 : 0 < 2 * (1 - β) * (1 + f) * (4 - β ^ 2 * f) + 2 * β ^ 2 := by
      rcases hb1.lt_or_eq with h | h
      · have : 0 < 1 - β := sub_pos.mpr h
        positivity
      · rw [h]
        norm_num
    rw [show ePNum δ f β =
        (1 - δ) * (4 - β ^ 2 * f) * (2 - β * (1 + f)) +
        δ * (2 * (1 - β) * (1 + f) * (4 - β ^ 2 * f) + 2 * β ^ 2) by
          unfold ePNum
          ring]
    rcases hd1.lt_or_eq with h | h
    · have : 0 < 1 - δ := sub_pos.mpr h
      exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hd h1.le)
    · rw [h]
      simpa using h1
  refine ⟨?_, hE⟩
  let L := 4 - β ^ 2 * (1 + f)
  let u := 2 * δ - β
  have hL : 0 < L := by
    unfold L
    linarith only [hf1, mul_le_of_le_one_left (show 0 ≤ 1 + f by positivity) hb2]
  rcases le_or_gt u 0 with hu | hu
  · have hid : (2 - β) * D δ f β = L * N5 δ f β - u * ePNum δ f β := by
      unfold L u D N5 ePNum
      ring
    apply pos_of_mul_pos_right (a := 2 - β) _ (by linarith only [hb1])
    rw [hid]
    exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hu hE.le).trans_lt (mul_pos hL h5))
  · have hgap : 0 ≤ L - 2 * u := by
      have hid : L - 2 * u = 4 * (1 - δ) + 2 * β * (1 - β) + β ^ 2 * (1 - f) := by
        unfold L u
        ring
      rw [hid]
      have := sub_nonneg.mpr hd1
      have := sub_nonneg.mpr hb1
      have := sub_pos.mpr hf1
      positivity
    have hid : 2 * D δ f β = (L - 2 * u) * (L + 2 * u) +
        L * (2 * β * u + (1 - f) * u ^ 2) := by
      unfold L u D
      ring
    apply pos_of_mul_pos_right (a := (2 : ℝ)) _ (by norm_num)
    rw [hid]
    have := sub_pos.mpr hf1
    positivity
