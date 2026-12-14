-- Prove2me | solution 1 for PlatformLeakage.Perfect.a9_ii
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:30.966641+00:00
-- url     : https://prove2.me/submissions/98a8cff2-307b-427d-84e8-33dd314b5546

import Mathlib
import Definitions.hex_03.hex_de.Def_PlatformLeakage_Perfect_Model

open PlatformLeakage.Perfect

private lemma margin_iff (n v r t m x y z : ℝ)
    (hn : 0 < n) (ht : 0 < t) (hm : 0 < m)
    (hx : 1 < x) (hy : 0 ≤ y) (hyx : y ≤ x) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hxv : t * (x ^ 2 - 1) = n * v) (hyr : t * (y ^ 2 - 1) = v - r)
    (hzn : n * z ^ 2 = n - 1) :
    (1 - m * (y - 1) ^ 2 / (m / n * (x - 1) ^ 2)) * ((n * v + t - t * x) / n) < r ↔
      v + t * (1 - ((1 - z) * x + z) ^ 2) < r := by
  have hx1 := sub_pos.mpr hx
  have hfee : n * v + t - t * x = t * x * (x - 1) := by
    linear_combination -hxv
  have hmargin :
      n * (x - 1) * ((1 - m * (y - 1) ^ 2 / (m / n * (x - 1) ^ 2)) *
        ((n * v + t - t * x) / n) - r) =
      n * t * (z * (x - 1)) ^ 2 - n * t * (x - y) ^ 2 := by
    calc
      _ = t * x * (x - 1) ^ 2 - n * t * x * (y - 1) ^ 2 - n * (x - 1) * r := by
        rw [hfee]
        field_simp
      _ = _ := by
        linear_combination (x - 1) * hxv - n * (x - 1) * hyr - t * (x - 1) ^ 2 * hzn
  have hb : 0 ≤ (1 - z) * x + z :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hz1) (zero_le_one.trans hx.le)) hz
  have hr : r = v + t * (1 - y ^ 2) := by linear_combination hyr
  rw [← sub_neg, ← mul_lt_mul_iff_right₀ (mul_pos hn hx1), mul_zero, hmargin,
    sub_neg, mul_lt_mul_iff_right₀ (mul_pos hn ht),
    sq_lt_sq₀ (mul_nonneg hz hx1.le) (sub_nonneg.mpr hyx),
    hr, add_lt_add_iff_left, mul_lt_mul_iff_right₀ ht, sub_lt_sub_iff_left, sq_lt_sq₀ hy hb]
  constructor <;> intro h <;> linarith only [h]

theorem solution (P : Params) (hP : P.Std) (j : PType) (hRo : P.Ro < P.v j) :
    (1 - g2 P 1 (P.v j - P.Ro) / g2 P (P.N j) (P.v j)) * g1 P (P.N j) (P.v j) < P.Ro ↔
      leakLo P j < P.Ro := by
  have hn1 : 1 ≤ (P.N j : ℝ) := by exact_mod_cast (hP.1 j).1
  have hn := lt_of_lt_of_le zero_lt_one hn1
  have hv := (hP.1 j).2.1
  have hmu := hP.2.2.1
  have hc := hP.2.2.2.1
  have hcs := hP.2.2.2.2.1
  have hr := hP.2.2.2.2.2.1
  have hphi : 0 < P.phi := by unfold Params.phi; positivity
  have ht := mul_pos hc hphi
  have hm := mul_pos (mul_pos hc hmu) hphi
  have hx : 1 < 1 + (P.N j : ℝ) * P.v j / (P.c * P.phi) :=
    lt_add_of_pos_right _ (div_pos (mul_pos hn hv) ht)
  have hy : 0 < 1 + (P.v j - P.Ro) / (P.c * P.phi) :=
    add_pos zero_lt_one (div_pos (sub_pos.mpr hRo) ht)
  have hz := div_nonneg (sub_nonneg.mpr hn1) hn.le
  unfold g1 g2 leakLo
  rw [div_one, one_mul]
  apply margin_iff _ _ _ _ _ _ _ _ hn ht hm
  · simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hx
  · exact Real.sqrt_nonneg _
  · apply Real.sqrt_le_sqrt
    exact add_le_add_right (div_le_div_of_nonneg_right
      ((sub_le_self _ hr).trans (le_mul_of_one_le_left hv.le hn1)) ht.le) _
  · exact Real.sqrt_nonneg _
  · rw [Real.sqrt_le_one, div_le_iff₀ hn, one_mul]
    exact sub_le_self _ zero_le_one
  · rw [Real.sq_sqrt (zero_le_one.trans hx.le), add_sub_cancel_left, mul_div_cancel₀ _ ht.ne']
  · rw [Real.sq_sqrt hy.le, add_sub_cancel_left, mul_div_cancel₀ _ ht.ne']
  · rw [Real.sq_sqrt hz, mul_div_cancel₀ _ hn.ne']
