-- Prove2me | solution 1 for PriorAgnosticAgg.Reg_known01_kong_all_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:48:22.960774+00:00
-- url     : https://prove2.me/submissions/7d8ffba5-980f-4156-851c-c4ad70a950dd

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two

universe u

namespace PriorAgnosticAgg

lemma binRegret_known_uninf (f : ℝ → ℝ → ℝ) (lam u v : ℝ) :
    binRegret f 0 1 lam u v 1 1 =
      ((1 - lam) * u + lam * v) * (f (lam * v / ((1 - lam) * u + lam * v)) lam
          - lam * v / ((1 - lam) * u + lam * v)) ^ 2
      + ((1 - lam) * (1 - u) + lam * (1 - v)) * (f (lam * (1 - v) / ((1 - lam) * (1 - u) + lam * (1 - v))) lam
          - lam * (1 - v) / ((1 - lam) * (1 - u) + lam * (1 - v))) ^ 2 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false, wavg]
  simp only [mul_one, mul_zero, zero_add, sub_self, zero_mul, add_zero]
  have h2 : lam / (1 - lam + lam) = lam := by rw [sub_add_cancel, div_one]
  rw [h2]


lemma kong_apply (e x₁ x₂ M O : ℝ) (h1 : 0 < x₁) (h1' : x₁ < 1) (h2 : 0 < x₂) (h2' : x₂ < 1)
    (hM : (x₁ + x₂) / 2 / (1 - (x₁ + x₂) / 2) = M) (hO : (1 - x₁) * (1 - x₂) / (x₁ * x₂) = O) :
    (1 - (x₁ + x₂) / 2) ^ e * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ e * x₁ * x₂ + ((x₁ + x₂) / 2) ^ e * (1 - x₁) * (1 - x₂))
      = 1 / (1 + M ^ e * O) := by
  have hm0 : 0 < (x₁ + x₂) / 2 := by linarith
  have hm1 : 0 < 1 - (x₁ + x₂) / 2 := by linarith
  have hA : 0 < (1 - (x₁ + x₂) / 2) ^ e := Real.rpow_pos_of_pos hm1 e
  have hB : 0 < ((x₁ + x₂) / 2) ^ e := Real.rpow_pos_of_pos hm0 e
  rw [← hM, ← hO, Real.div_rpow hm0.le hm1.le]
  generalize (1 - (x₁ + x₂) / 2) ^ e = A at hA ⊢
  generalize ((x₁ + x₂) / 2) ^ e = B at hB ⊢
  have hx : 0 < x₁ * x₂ := mul_pos h1 h2
  field_simp

lemma rpow_lb_cert (M L q : ℝ) (a : ℕ) (D : ℕ) (hM : 0 < M) (hL : 0 ≤ L) (hD : 0 < D)
    (hq : q = a / D) (h : L ^ D ≤ M ^ a) : L ≤ M ^ q := by
  have hD' : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  calc L = (L ^ D) ^ ((D:ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hL hD.ne').symm
    _ ≤ (M ^ a) ^ ((D:ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = M ^ q := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hM.le, div_eq_mul_inv]

lemma rpow_ub_cert (M U q : ℝ) (a : ℕ) (D : ℕ) (hM : 0 < M) (hU : 0 ≤ U) (hD : 0 < D)
    (hq : q = a / D) (h : M ^ a ≤ U ^ D) : M ^ q ≤ U := by
  have hD' : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  calc M ^ q = (M ^ a) ^ ((D:ℝ)⁻¹) := by
        rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hM.le, div_eq_mul_inv]
    _ ≤ (U ^ D) ^ ((D:ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = U := Real.pow_rpow_inv_natCast hU hD.ne'

lemma rpow_eq_inv_neg (M q : ℝ) (hM : 0 < M) : M ^ q = (M⁻¹) ^ (-q) := by
  rw [Real.inv_rpow hM.le, ← Real.rpow_neg hM.le, neg_neg]

lemma lbP (M L q : ℝ) (a D : ℕ) (hM : 0 < M) (hL : 0 ≤ L) (hD : 0 < D) (hq : q = a / D)
    (h : L ^ D ≤ M ^ a) : L ≤ M ^ q := rpow_lb_cert M L q a D hM hL hD hq h
lemma lbN (M L q : ℝ) (a D : ℕ) (hM : 0 < M) (hL : 0 ≤ L) (hD : 0 < D) (hq : q = -(a / D))
    (h : L ^ D ≤ (M⁻¹) ^ a) : L ≤ M ^ q := by
  rw [rpow_eq_inv_neg M q hM]
  exact rpow_lb_cert _ _ _ a D (inv_pos.2 hM) hL hD (by rw [hq, neg_neg]) h
lemma ubP (M U q : ℝ) (a D : ℕ) (hM : 0 < M) (hU : 0 ≤ U) (hD : 0 < D) (hq : q = a / D)
    (h : M ^ a ≤ U ^ D) : M ^ q ≤ U := rpow_ub_cert M U q a D hM hU hD hq h
lemma ubN (M U q : ℝ) (a D : ℕ) (hM : 0 < M) (hU : 0 ≤ U) (hD : 0 < D) (hq : q = -(a / D))
    (h : (M⁻¹) ^ a ≤ U ^ D) : M ^ q ≤ U := by
  rw [rpow_eq_inv_neg M q hM]
  exact rpow_ub_cert _ _ _ a D (inv_pos.2 hM) hU hD (by rw [hq, neg_neg]) h

lemma fdec {L y O : ℝ} (hL : 0 ≤ L) (hy : L ≤ y) (hO : 0 < O) : 1 / (1 + y * O) ≤ 1 / (1 + L * O) := by
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith
lemma finc {y U O : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ U) (hO : 0 < O) : 1 / (1 + U * O) ≤ 1 / (1 + y * O) := by
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

lemma lb_below {x hi t : ℝ} (h : x ≤ hi) (hc : hi ≤ t) : (t - hi) ^ 2 ≤ (x - t) ^ 2 := by nlinarith
lemma lb_above {x lo t : ℝ} (h : lo ≤ x) (hc : t ≤ lo) : (lo - t) ^ 2 ≤ (x - t) ^ 2 := by nlinarith


theorem binRegret_kongA_ge (l : ℝ) (hl : l ≤ 11/10) :
    (243/10000 : ℝ) ≤ binRegret (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      0 1 (22/25) 0 (953/1000) 1 1 := by
  rw [binRegret_known_uninf]
  have e1 : (1 - (22/25:ℝ)) * 0 + 22/25 * (953/1000) = 10483/12500 := by norm_num
  have e2 : (1 - (22/25:ℝ)) * (1 - 0) + 22/25 * (1 - 953/1000) = 2017/12500 := by norm_num
  have e3 : (22/25:ℝ) * (1 - 953/1000) / (2017/12500) = 517/2017 := by norm_num
  rw [e1, e2, e3]
  rw [kong_apply (2 * l - 1) (517/2017) (22/25) (57299/43551) (2250/5687) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hy : (57299/43551:ℝ) ^ (2 * l - 1) ≤ (46636783/33554432:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 * l - 1 ≤ (6/5:ℝ))).trans
      (ubP (57299/43551:ℝ) (46636783/33554432:ℝ) (6/5:ℝ) 6 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hy0 : 0 ≤ (57299/43551:ℝ) ^ (2 * l - 1) := Real.rpow_nonneg (by norm_num) _
  have hsq := lb_above (finc hy0 hy (by norm_num : (0:ℝ) < 2250/5687))
    (by norm_num : (517/2017:ℝ) ≤ 1 / (1 + (46636783/33554432:ℝ) * (2250/5687)))
  have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 10483/12500)
    (sq_nonneg ((fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (22/25 * (953/1000) / (10483/12500)) (22/25)
        - 22/25 * (953/1000) / (10483/12500)))
  have hnum : (243/10000:ℝ) ≤ 2017/12500 * (1 / (1 + (46636783/33554432:ℝ) * (2250/5687)) - 517/2017) ^ 2 := by
    norm_num
  nlinarith

lemma kongB_inst_eq (f : ℝ → ℝ → ℝ) :
    binRegret f 0 1 (3/8) (3/32) (13/20) (3/32) (13/20) =
      33573/204800 * (f (104/129) (104/129) - 10816/11191) ^ 2 + 28347/204800 * (f (104/129) (168/893) - 5824/9449) ^ 2 +
      28347/204800 * (f (168/893) (104/129) - 5824/9449) ^ 2 + 114533/204800 * (f (168/893) (168/893) - 9408/114533) ^ 2 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  ring

lemma binRegret_kongB (l : ℝ) : binRegret (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      0 1 (3/8) (3/32) (13/20) (3/32) (13/20) = (33573/204800:ℝ) * (1 / (1 + (104/25:ℝ) ^ (2 * l - 1) * (625/10816:ℝ)) - (10816/11191:ℝ)) ^ 2 + (28347/102400:ℝ) * (1 / (1 + (57272/57925:ℝ) ^ (2 * l - 1) * (18125/17472:ℝ)) - (5824/9449:ℝ)) ^ 2 + (114533/204800:ℝ) * (1 / (1 + (168/725:ℝ) ^ (2 * l - 1) * (525625/28224:ℝ)) - (9408/114533:ℝ)) ^ 2 := by
  rw [kongB_inst_eq]
  rw [kong_apply _ (104/129) (104/129) (104/25) (625/10816) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    kong_apply _ (104/129) (168/893) (57272/57925) (18125/17472) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    kong_apply _ (168/893) (104/129) (57272/57925) (18125/17472) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    kong_apply _ (168/893) (168/893) (168/725) (525625/28224) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  ring

lemma GB_0 (l : ℝ) (ha : (11/10:ℝ) ≤ l) (hb : l ≤ (27/20:ℝ)) :
    (243/10000:ℝ) ≤ (33573/204800:ℝ) * (1 / (1 + (104/25:ℝ) ^ (2 * l - 1) * (625/10816:ℝ)) - (10816/11191:ℝ)) ^ 2 + (28347/102400:ℝ) * (1 / (1 + (57272/57925:ℝ) ^ (2 * l - 1) * (18125/17472:ℝ)) - (5824/9449:ℝ)) ^ 2 + (114533/204800:ℝ) * (1 / (1 + (168/725:ℝ) ^ (2 * l - 1) * (525625/28224:ℝ)) - (9408/114533:ℝ)) ^ 2 := by
  have y1 : (1485086927/268435456:ℝ) ≤ (104/25:ℝ) ^ (2 * l - 1) := (lbP (104/25:ℝ) (1485086927/268435456:ℝ) (6/5:ℝ) 6 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (1485086927/268435456:ℝ) * (625/10816:ℝ)) ≤ (10816/11191:ℝ))
  have y2 : (131655681/134217728:ℝ) ≤ (57272/57925:ℝ) ^ (2 * l - 1) := (lbP (57272/57925:ℝ) (131655681/134217728:ℝ) (17/10:ℝ) 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e2 := lb_below (fdec (by norm_num) y2 (by norm_num)) (by norm_num : 1 / (1 + (131655681/134217728:ℝ) * (18125/17472:ℝ)) ≤ (5824/9449:ℝ))
  have y3 : (168/725:ℝ) ^ (2 * l - 1) ≤ (46430719/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans (ubP (168/725:ℝ) (46430719/268435456:ℝ) (6/5:ℝ) 6 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e3 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y3 (by norm_num)) (by norm_num : (9408/114533:ℝ) ≤ 1 / (1 + (46430719/268435456:ℝ) * (525625/28224:ℝ)))
  have num : (243/10000:ℝ) ≤ (33573/204800:ℝ) * ((10816/11191:ℝ) - 1 / (1 + (1485086927/268435456:ℝ) * (625/10816:ℝ))) ^ 2 + (28347/102400:ℝ) * ((5824/9449:ℝ) - 1 / (1 + (131655681/134217728:ℝ) * (18125/17472:ℝ))) ^ 2 + (114533/204800:ℝ) * (1 / (1 + (46430719/268435456:ℝ) * (525625/28224:ℝ)) - (9408/114533:ℝ)) ^ 2 := by norm_num
  linear_combination num + (33573/204800:ℝ) * e1 + (28347/102400:ℝ) * e2 + (114533/204800:ℝ) * e3

lemma GB_1 (l : ℝ) (ha : (27/20:ℝ) ≤ l) (hb : l ≤ (3/2:ℝ)) :
    (243/10000:ℝ) ≤ (33573/204800:ℝ) * (1 / (1 + (104/25:ℝ) ^ (2 * l - 1) * (625/10816:ℝ)) - (10816/11191:ℝ)) ^ 2 + (28347/102400:ℝ) * (1 / (1 + (57272/57925:ℝ) ^ (2 * l - 1) * (18125/17472:ℝ)) - (5824/9449:ℝ)) ^ 2 + (114533/204800:ℝ) * (1 / (1 + (168/725:ℝ) ^ (2 * l - 1) * (525625/28224:ℝ)) - (9408/114533:ℝ)) ^ 2 := by
  have y1 : (3028994889/268435456:ℝ) ≤ (104/25:ℝ) ^ (2 * l - 1) := (lbP (104/25:ℝ) (3028994889/268435456:ℝ) (17/10:ℝ) 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (3028994889/268435456:ℝ) * (625/10816:ℝ)) ≤ (10816/11191:ℝ))
  have y2 : (262417317/268435456:ℝ) ≤ (57272/57925:ℝ) ^ (2 * l - 1) := (lbP (57272/57925:ℝ) (262417317/268435456:ℝ) (2:ℝ) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e2 := lb_below (fdec (by norm_num) y2 (by norm_num)) (by norm_num : 1 / (1 + (262417317/268435456:ℝ) * (18125/17472:ℝ)) ≤ (5824/9449:ℝ))
  have y3 : (168/725:ℝ) ^ (2 * l - 1) ≤ (2793837/33554432:ℝ) := (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans (ubP (168/725:ℝ) (2793837/33554432:ℝ) (17/10:ℝ) 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e3 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y3 (by norm_num)) (by norm_num : (9408/114533:ℝ) ≤ 1 / (1 + (2793837/33554432:ℝ) * (525625/28224:ℝ)))
  have num : (243/10000:ℝ) ≤ (33573/204800:ℝ) * ((10816/11191:ℝ) - 1 / (1 + (3028994889/268435456:ℝ) * (625/10816:ℝ))) ^ 2 + (28347/102400:ℝ) * ((5824/9449:ℝ) - 1 / (1 + (262417317/268435456:ℝ) * (18125/17472:ℝ))) ^ 2 + (114533/204800:ℝ) * (1 / (1 + (2793837/33554432:ℝ) * (525625/28224:ℝ)) - (9408/114533:ℝ)) ^ 2 := by norm_num
  linear_combination num + (33573/204800:ℝ) * e1 + (28347/102400:ℝ) * e2 + (114533/204800:ℝ) * e3

lemma GB_tail (l : ℝ) (hl : (3/2:ℝ) ≤ l) :
    (243/10000:ℝ) ≤ (33573/204800:ℝ) * (1 / (1 + (104/25:ℝ) ^ (2 * l - 1) * (625/10816:ℝ)) - (10816/11191:ℝ)) ^ 2 + (28347/102400:ℝ) * (1 / (1 + (57272/57925:ℝ) ^ (2 * l - 1) * (18125/17472:ℝ)) - (5824/9449:ℝ)) ^ 2 + (114533/204800:ℝ) * (1 / (1 + (168/725:ℝ) ^ (2 * l - 1) * (525625/28224:ℝ)) - (9408/114533:ℝ)) ^ 2 := by
  have y1 : (4645436627/268435456:ℝ) ≤ (104/25:ℝ) ^ (2 * l - 1) := (lbP (104/25:ℝ) (4645436627/268435456:ℝ) (2:ℝ) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (4645436627/268435456:ℝ) * (625/10816:ℝ)) ≤ (10816/11191:ℝ))
  have e2 := sq_nonneg (1 / (1 + (57272/57925:ℝ) ^ (2 * l - 1) * (18125/17472:ℝ)) - (5824/9449:ℝ))
  have y3 : (168/725:ℝ) ^ (2 * l - 1) ≤ (14413931/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans (ubP (168/725:ℝ) (14413931/268435456:ℝ) (2:ℝ) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e3 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y3 (by norm_num)) (by norm_num : (9408/114533:ℝ) ≤ 1 / (1 + (14413931/268435456:ℝ) * (525625/28224:ℝ)))
  have num : (243/10000:ℝ) ≤ (33573/204800:ℝ) * ((10816/11191:ℝ) - 1 / (1 + (4645436627/268435456:ℝ) * (625/10816:ℝ))) ^ 2 + 0 + (114533/204800:ℝ) * (1 / (1 + (14413931/268435456:ℝ) * (525625/28224:ℝ)) - (9408/114533:ℝ)) ^ 2 := by norm_num
  linear_combination num + (33573/204800:ℝ) * e1 + (28347/102400:ℝ) * e2 + (114533/204800:ℝ) * e3

lemma GB_ge (l : ℝ) (hl : (11/10:ℝ) ≤ l) :
    (243/10000:ℝ) ≤ (33573/204800:ℝ) * (1 / (1 + (104/25:ℝ) ^ (2 * l - 1) * (625/10816:ℝ)) - (10816/11191:ℝ)) ^ 2 + (28347/102400:ℝ) * (1 / (1 + (57272/57925:ℝ) ^ (2 * l - 1) * (18125/17472:ℝ)) - (5824/9449:ℝ)) ^ 2 + (114533/204800:ℝ) * (1 / (1 + (168/725:ℝ) ^ (2 * l - 1) * (525625/28224:ℝ)) - (9408/114533:ℝ)) ^ 2 := by
  have hl0 := hl
  rcases le_total l (3/2:ℝ) with hl1 | hl1
  · rcases le_total l (27/20:ℝ) with h1 | h1
    · exact GB_0 l hl0 h1
    · exact GB_1 l h1 hl1
  · exact GB_tail l hl1

theorem binRegret_kong_known_all_ge (l : ℝ) :
    (243/10000 : ℝ) ≤ binRegret (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) 0 1 (22/25) 0 (953/1000) 1 1 ∨
    (243/10000 : ℝ) ≤ binRegret (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) 0 1 (3/8) (3/32) (13/20) (3/32) (13/20) := by
  rcases le_total l (11/10) with h | h
  · exact Or.inl (binRegret_kongA_ge l h)
  · right; rw [binRegret_kongB]; exact GB_ge l h

theorem Reg_known01_kong_all_ge :
    (((243/10000 : ℝ)) : EReal) ≤
      ⨅ l : ℝ, Reg.{u} (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  refine le_iInf fun l => ?_
  have hmono : Reg.{u} (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals) ≤
      Reg.{u} (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
    unfold Reg
    exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI ∧ J.θ₁ = 0 ∧ J.θ₂ = 1) =>
      ((regret (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) J : ℝ) : EReal)) I ⟨hI.1, hI.2.1, hI.2.2.1⟩
  rcases binRegret_kong_known_all_ge l with h | h
  · exact le_trans (EReal.coe_le_coe_iff.mpr h) (le_trans (binRegret_le_Reg_two.{u} _ 0 1
      (by norm_num [IsStatePair]) (22/25) 0 (953/1000) 1 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) hmono)
  · exact le_trans (EReal.coe_le_coe_iff.mpr h) (le_trans (binRegret_le_Reg_two.{u} _ 0 1
      (by norm_num [IsStatePair]) (3/8) (3/32) (13/20) (3/32) (13/20) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) hmono)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (((243/10000 : ℝ)) : EReal) ≤
      ⨅ l : ℝ, Reg.{u} (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) :=
  PriorAgnosticAgg.Reg_known01_kong_all_ge
