-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.trk_zero_determinant_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:23:25.620123+00:00
-- url     : https://prove2.me/submissions/cd59b49d-5145-4729-8181-5808d1112f3d

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X
import Theorems.hex_a5.hex_19.Thm_MitoTwoBandCubicHopfieldCert_cubic_hopfield_trk_cancellation

open MitoTwoBandCubicHopfieldCert

theorem solution (wc w1 w2 g1 g2 : Int)
    (hwc : 0 < wc) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    Q3_expanded 0 wc w1 w2 g1 g2 = -(w1 * w2 * (wc * wc) * (w1 * w1) * (w2 * w2)) /\
    Q3_expanded 0 wc w1 w2 g1 g2 < 0 := by
  rw [cubic_hopfield_trk_cancellation]
  unfold Q3_factored
  have h0 : 4 * wc * 0 * (g1 * g1 * w2 * (0 - w2 * w2) + g2 * g2 * w1 * (0 - w1 * w1)) = 0 := by
    simp
  have h1 :
      w1 * w2 * (0 - wc * wc) * (0 - w1 * w1) * (0 - w2 * w2) =
      -(w1 * w2 * (wc * wc) * (w1 * w1) * (w2 * w2)) := by
    simp [Int.zero_sub, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  have hpos : 0 < w1 * w2 * (wc * wc) * (w1 * w1) * (w2 * w2) := by
    have h12 : 0 < w1 * w2 := Int.mul_pos hw1 hw2
    have hwc2 : 0 < wc * wc := Int.mul_pos hwc hwc
    have hw12 : 0 < w1 * w1 := Int.mul_pos hw1 hw1
    have hw22 : 0 < w2 * w2 := Int.mul_pos hw2 hw2
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos h12 hwc2) hw12) hw22
  rw [h0, h1, Int.sub_zero]
  exact ⟨rfl, by omega⟩
