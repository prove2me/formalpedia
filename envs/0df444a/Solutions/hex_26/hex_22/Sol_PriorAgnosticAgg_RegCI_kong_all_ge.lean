-- Prove2me | solution 1 for PriorAgnosticAgg.RegCI_kong_all_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:39:58.599877+00:00
-- url     : https://prove2.me/submissions/1ac67097-1e98-4d68-b2ad-9cd2744de80a

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two

universe u

namespace PriorAgnosticAgg

lemma kong_inst_eq (f : ℝ → ℝ → ℝ) :
    binRegret f (1/4) 1 (7/11) (1/4) 1 (1/4) 1 =
      9/44 * (f (1/4) (1/4) - 1/4) ^ 2 + 3/44 * (f (1/4) (29/32) - 1/4) ^ 2 +
      3/44 * (f (29/32) (1/4) - 1/4) ^ 2 + 29/44 * (f (29/32) (29/32) - 113/116) ^ 2 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  ring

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

lemma binRegret_kong_fam (l : ℝ) : binRegret (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      (1/4) 1 (7/11) (1/4) 1 (1/4) 1 = (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  rw [kong_inst_eq]
  rw [kong_apply _ (1/4) (1/4) (1/3) 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    kong_apply _ (1/4) (29/32) (37/27) (9/29) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    kong_apply _ (29/32) (1/4) (37/27) (9/29) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    kong_apply _ (29/32) (29/32) (29/3) (9/841) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  ring

lemma GP_0 (l : ℝ) (ha : (0:ℝ) ≤ l) (hb : l ≤ (1/4:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (58117981/33554432:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbN (1/3:ℝ) (58117981/33554432:ℝ) (-1/2:ℝ) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (58117981/33554432:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (114654447/134217728:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubN (37/27:ℝ) (114654447/134217728:ℝ) (-1/2:ℝ) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (114654447/134217728:ℝ) * (9/29:ℝ)))
  have y3 : (29/3:ℝ) ^ (2 * l - 1) ≤ (43168953/134217728:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubN (29/3:ℝ) (43168953/134217728:ℝ) (-1/2:ℝ) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e3 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y3 (by norm_num)) (by norm_num : (113/116:ℝ) ≤ 1 / (1 + (43168953/134217728:ℝ) * (9/841:ℝ)))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (58117981/33554432:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (114654447/134217728:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (43168953/134217728:ℝ) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_1 (l : ℝ) (ha : (1/4:ℝ) ≤ l) (hb : l ≤ (1/2:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (1:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (1:ℝ) (0:ℝ) 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (1:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (1:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (1:ℝ) (0:ℝ) 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (1:ℝ) * (9/29:ℝ)))
  have y3 : (29/3:ℝ) ^ (2 * l - 1) ≤ (1:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (29/3:ℝ) (1:ℝ) (0:ℝ) 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e3 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y3 (by norm_num)) (by norm_num : (113/116:ℝ) ≤ 1 / (1 + (1:ℝ) * (9/841:ℝ)))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (1:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (1:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (1:ℝ) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_2 (l : ℝ) (ha : (1/2:ℝ) ≤ l) (hb : l ≤ (3/4:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (77490641/134217728:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (77490641/134217728:ℝ) (1/2:ℝ) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (77490641/134217728:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (157119057/134217728:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (157119057/134217728:ℝ) (1/2:ℝ) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (157119057/134217728:ℝ) * (9/29:ℝ)))
  have e3 := sq_nonneg (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (77490641/134217728:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (157119057/134217728:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + 0 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_3 (l : ℝ) (ha : (3/4:ℝ) ≤ l) (hb : l ≤ (7/8:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (117760309/268435456:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (117760309/268435456:ℝ) (3/4:ℝ) 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (117760309/268435456:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (339991727/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (339991727/268435456:ℝ) (3/4:ℝ) 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (339991727/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (834599749/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (834599749/268435456:ℝ) (1/2:ℝ) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (834599749/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (117760309/268435456:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (339991727/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (834599749/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_4 (l : ℝ) (ha : (7/8:ℝ) ≤ l) (hb : l ≤ (57/64:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (113786017/268435456:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (113786017/268435456:ℝ) (25/32:ℝ) 25 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (113786017/268435456:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (343355917/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (343355917/268435456:ℝ) (25/32:ℝ) 25 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (343355917/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (1471625945/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1471625945/268435456:ℝ) (3/4:ℝ) 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1471625945/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (113786017/268435456:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (343355917/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1471625945/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_5 (l : ℝ) (ha : (57/64:ℝ) ≤ l) (hb : l ≤ (29/32:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (54972927/134217728:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (54972927/134217728:ℝ) (13/16:ℝ) 13 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (54972927/134217728:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (346753395/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (346753395/268435456:ℝ) (13/16:ℝ) 13 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (346753395/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (1579746253/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1579746253/268435456:ℝ) (25/32:ℝ) 25 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1579746253/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (54972927/134217728:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (346753395/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1579746253/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_6 (l : ℝ) (ha : (29/32:ℝ) ≤ l) (hb : l ≤ (117/128:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (54037325/134217728:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (54037325/134217728:ℝ) (53/64:ℝ) 53 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (54037325/134217728:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (21779045/16777216:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (21779045/16777216:ℝ) (53/64:ℝ) 53 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (21779045/16777216:ℝ) * (9/29:ℝ)))
  have y3 : (847905079/134217728:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (847905079/134217728:ℝ) (13/16:ℝ) 13 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (847905079/134217728:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (54037325/134217728:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (21779045/16777216:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (847905079/134217728:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_7 (l : ℝ) (ha : (117/128:ℝ) ≤ l) (hb : l ≤ (59/64:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (26558823/67108864:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (26558823/67108864:ℝ) (27/32:ℝ) 27 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (26558823/67108864:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (350184491/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (350184491/268435456:ℝ) (27/32:ℝ) 27 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (350184491/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (1757001699/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1757001699/268435456:ℝ) (53/64:ℝ) 53 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1757001699/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (26558823/67108864:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (350184491/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1757001699/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_8 (l : ℝ) (ha : (59/64:ℝ) ≤ l) (hb : l ≤ (237/256:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (52663693/134217728:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (52663693/134217728:ℝ) (109/128:ℝ) 109 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (52663693/134217728:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (351047557/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (351047557/268435456:ℝ) (109/128:ℝ) 109 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (351047557/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (1820401273/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1820401273/268435456:ℝ) (27/32:ℝ) 27 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1820401273/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (52663693/134217728:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (351047557/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1820401273/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_9 (l : ℝ) (ha : (237/256:ℝ) ≤ l) (hb : l ≤ (119/128:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (13053405/33554432:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (13053405/33554432:ℝ) (55/64:ℝ) 55 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (13053405/33554432:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (351912749/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (351912749/268435456:ℝ) (55/64:ℝ) 55 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (351912749/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (463238465/67108864:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (463238465/67108864:ℝ) (109/128:ℝ) 109 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (463238465/67108864:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (13053405/33554432:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (351912749/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (463238465/67108864:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_10 (l : ℝ) (ha : (119/128:ℝ) ≤ l) (hb : l ≤ (239/256:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (51767393/134217728:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (51767393/134217728:ℝ) (111/128:ℝ) 111 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (51767393/134217728:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (176390037/134217728:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (176390037/134217728:ℝ) (111/128:ℝ) 111 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (176390037/134217728:ℝ) * (9/29:ℝ)))
  have y3 : (1886088555/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1886088555/268435456:ℝ) (55/64:ℝ) 55 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1886088555/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (51767393/134217728:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (176390037/134217728:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1886088555/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_11 (l : ℝ) (ha : (239/256:ℝ) ≤ l) (hb : l ≤ (15/16:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (102649959/268435456:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (102649959/268435456:ℝ) (7/8:ℝ) 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (102649959/268435456:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (353649537/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (353649537/268435456:ℝ) (7/8:ℝ) 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (353649537/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (1919815767/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1919815767/268435456:ℝ) (111/128:ℝ) 111 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1919815767/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (102649959/268435456:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (353649537/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1919815767/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_12 (l : ℝ) (ha : (15/16:ℝ) ≤ l) (hb : l ≤ (481/512:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (102210385/268435456:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (102210385/268435456:ℝ) (225/256:ℝ) 225 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (102210385/268435456:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (22130317/16777216:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (22130317/16777216:ℝ) (225/256:ℝ) 225 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (22130317/16777216:ℝ) * (9/29:ℝ)))
  have y3 : (1954146093/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1954146093/268435456:ℝ) (7/8:ℝ) 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1954146093/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (102210385/268435456:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (22130317/16777216:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1954146093/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_13 (l : ℝ) (ha : (481/512:ℝ) ≤ l) (hb : l ≤ (241/256:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (50886347/134217728:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (50886347/134217728:ℝ) (113/128:ℝ) 113 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (50886347/134217728:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (354521143/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (354521143/268435456:ℝ) (113/128:ℝ) 113 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (354521143/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (1971540787/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1971540787/268435456:ℝ) (225/256:ℝ) 225 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1971540787/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (50886347/134217728:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (354521143/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1971540787/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_14 (l : ℝ) (ha : (241/256:ℝ) ≤ l) (hb : l ≤ (483/512:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (25334219/67108864:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (25334219/67108864:ℝ) (227/256:ℝ) 227 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (25334219/67108864:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (354957751/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (354957751/268435456:ℝ) (227/256:ℝ) 227 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (354957751/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (1989090317/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1989090317/268435456:ℝ) (113/128:ℝ) 113 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1989090317/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (25334219/67108864:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (354957751/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1989090317/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_15 (l : ℝ) (ha : (483/512:ℝ) ≤ l) (hb : l ≤ (121/128:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (50451463/134217728:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (50451463/134217728:ℝ) (57/64:ℝ) 57 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (50451463/134217728:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (355394897/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (355394897/268435456:ℝ) (57/64:ℝ) 57 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (355394897/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (62712377/8388608:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (62712377/8388608:ℝ) (227/256:ℝ) 227 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (62712377/8388608:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (50451463/134217728:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (355394897/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (62712377/8388608:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_16 (l : ℝ) (ha : (121/128:ℝ) ≤ l) (hb : l ≤ (485/512:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (100470833/268435456:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (100470833/268435456:ℝ) (229/256:ℝ) 229 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (100470833/268435456:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (355832581/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (355832581/268435456:ℝ) (229/256:ℝ) 229 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (355832581/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (2024659417/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (2024659417/268435456:ℝ) (57/64:ℝ) 57 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (2024659417/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (100470833/268435456:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (355832581/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (2024659417/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_17 (l : ℝ) (ha : (485/512:ℝ) ≤ l) (hb : l ≤ (243/256:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (100040591/268435456:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (100040591/268435456:ℝ) (115/128:ℝ) 115 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (100040591/268435456:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (89067701/67108864:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (89067701/67108864:ℝ) (115/128:ℝ) 115 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (89067701/67108864:ℝ) * (9/29:ℝ)))
  have y3 : (510670445/67108864:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (510670445/67108864:ℝ) (229/256:ℝ) 229 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (510670445/67108864:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (100040591/268435456:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (89067701/67108864:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (510670445/67108864:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_18 (l : ℝ) (ha : (243/256:ℝ) ≤ l) (hb : l ≤ (487/512:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (99612191/268435456:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (99612191/268435456:ℝ) (231/256:ℝ) 231 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (99612191/268435456:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (356709567/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (356709567/268435456:ℝ) (231/256:ℝ) 231 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (356709567/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (2060864567/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (2060864567/268435456:ℝ) (115/128:ℝ) 115 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (2060864567/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (99612191/268435456:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (356709567/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (2060864567/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_19 (l : ℝ) (ha : (487/512:ℝ) ≤ l) (hb : l ≤ (489/512:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (12345111/33554432:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (12345111/33554432:ℝ) (233/256:ℝ) 233 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (12345111/33554432:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (178794357/134217728:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (178794357/134217728:ℝ) (233/256:ℝ) 233 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (178794357/134217728:ℝ) * (9/29:ℝ)))
  have y3 : (259901151/33554432:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (259901151/33554432:ℝ) (231/256:ℝ) 231 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (259901151/33554432:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (12345111/33554432:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (178794357/134217728:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (259901151/33554432:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_20 (l : ℝ) (ha : (489/512:ℝ) ≤ l) (hb : l ≤ (491/512:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (97916859/268435456:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (97916859/268435456:ℝ) (235/256:ℝ) 235 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (97916859/268435456:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (89617507/67108864:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (89617507/67108864:ℝ) (235/256:ℝ) 235 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (89617507/67108864:ℝ) * (9/29:ℝ)))
  have y3 : (1058194911/134217728:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1058194911/134217728:ℝ) (233/256:ℝ) 233 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1058194911/134217728:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (97916859/268435456:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (89617507/67108864:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1058194911/134217728:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_21 (l : ℝ) (ha : (491/512:ℝ) ≤ l) (hb : l ≤ (493/512:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (24270011/67108864:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (24270011/67108864:ℝ) (237/256:ℝ) 237 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (24270011/67108864:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (359353515/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (359353515/268435456:ℝ) (237/256:ℝ) 237 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (359353515/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (269279413/33554432:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (269279413/33554432:ℝ) (235/256:ℝ) 235 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (269279413/33554432:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (24270011/67108864:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (359353515/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (269279413/33554432:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_22 (l : ℝ) (ha : (493/512:ℝ) ≤ l) (hb : l ≤ (495/512:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (24062595/67108864:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (24062595/67108864:ℝ) (239/256:ℝ) 239 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (24062595/67108864:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (180119589/134217728:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (180119589/134217728:ℝ) (239/256:ℝ) 239 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (180119589/134217728:ℝ) * (9/29:ℝ)))
  have y3 : (1096378771/134217728:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1096378771/134217728:ℝ) (237/256:ℝ) 237 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1096378771/134217728:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (24062595/67108864:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (180119589/134217728:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1096378771/134217728:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_23 (l : ℝ) (ha : (495/512:ℝ) ≤ l) (hb : l ≤ (499/512:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (11826533/33554432:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (11826533/33554432:ℝ) (243/256:ℝ) 243 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (11826533/33554432:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (362017059/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (362017059/268435456:ℝ) (243/256:ℝ) 243 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (362017059/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (1115984319/134217728:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1115984319/134217728:ℝ) (239/256:ℝ) 239 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1115984319/134217728:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (11826533/33554432:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (362017059/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1115984319/134217728:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_24 (l : ℝ) (ha : (499/512:ℝ) ≤ l) (hb : l ≤ (503/512:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (93002027/268435456:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (93002027/268435456:ℝ) (247/256:ℝ) 247 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (93002027/268435456:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (363803715/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (363803715/268435456:ℝ) (247/256:ℝ) 247 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (363803715/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (2312506899/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (2312506899/268435456:ℝ) (243/256:ℝ) 243 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (2312506899/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (93002027/268435456:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (363803715/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (2312506899/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_25 (l : ℝ) (ha : (503/512:ℝ) ≤ l) (hb : l ≤ (511/512:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (89863303/268435456:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := (lbP (1/3:ℝ) (89863303/268435456:ℝ) (255/256:ℝ) 255 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (89863303/268435456:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (183701761/134217728:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (183701761/134217728:ℝ) (255/256:ℝ) 255 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (183701761/134217728:ℝ) * (9/29:ℝ)))
  have y3 : (2395951299/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (2395951299/268435456:ℝ) (247/256:ℝ) 247 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (2395951299/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (89863303/268435456:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (183701761/134217728:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (2395951299/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GP_26 (l : ℝ) (ha : (511/512:ℝ) ≤ l) (hb : l ≤ (1:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have e1 := sq_nonneg (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (91963999/67108864:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (91963999/67108864:ℝ) (1:ℝ) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (91963999/67108864:ℝ) * (9/29:ℝ)))
  have y3 : (40187215/4194304:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (40187215/4194304:ℝ) (255/256:ℝ) 255 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (40187215/4194304:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ 0 + (3/22:ℝ) * (1 / (1 + (91963999/67108864:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (40187215/4194304:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GK_ge (l : ℝ) (hl0 : (0:ℝ) ≤ l) (hl1 : l ≤ 1) : (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  rcases le_total l (481/512:ℝ) with h13 | h13
  · rcases le_total l (29/32:ℝ) with h6 | h6
    · rcases le_total l (3/4:ℝ) with h3 | h3
      · rcases le_total l (1/4:ℝ) with h1 | h1
        · exact GP_0 l hl0 h1
        · rcases le_total l (1/2:ℝ) with h2 | h2
          · exact GP_1 l h1 h2
          · exact GP_2 l h2 h3
      · rcases le_total l (7/8:ℝ) with h4 | h4
        · exact GP_3 l h3 h4
        · rcases le_total l (57/64:ℝ) with h5 | h5
          · exact GP_4 l h4 h5
          · exact GP_5 l h5 h6
    · rcases le_total l (237/256:ℝ) with h9 | h9
      · rcases le_total l (117/128:ℝ) with h7 | h7
        · exact GP_6 l h6 h7
        · rcases le_total l (59/64:ℝ) with h8 | h8
          · exact GP_7 l h7 h8
          · exact GP_8 l h8 h9
      · rcases le_total l (239/256:ℝ) with h11 | h11
        · rcases le_total l (119/128:ℝ) with h10 | h10
          · exact GP_9 l h9 h10
          · exact GP_10 l h10 h11
        · rcases le_total l (15/16:ℝ) with h12 | h12
          · exact GP_11 l h11 h12
          · exact GP_12 l h12 h13
  · rcases le_total l (489/512:ℝ) with h20 | h20
    · rcases le_total l (121/128:ℝ) with h16 | h16
      · rcases le_total l (241/256:ℝ) with h14 | h14
        · exact GP_13 l h13 h14
        · rcases le_total l (483/512:ℝ) with h15 | h15
          · exact GP_14 l h14 h15
          · exact GP_15 l h15 h16
      · rcases le_total l (243/256:ℝ) with h18 | h18
        · rcases le_total l (485/512:ℝ) with h17 | h17
          · exact GP_16 l h16 h17
          · exact GP_17 l h17 h18
        · rcases le_total l (487/512:ℝ) with h19 | h19
          · exact GP_18 l h18 h19
          · exact GP_19 l h19 h20
    · rcases le_total l (495/512:ℝ) with h23 | h23
      · rcases le_total l (491/512:ℝ) with h21 | h21
        · exact GP_20 l h20 h21
        · rcases le_total l (493/512:ℝ) with h22 | h22
          · exact GP_21 l h21 h22
          · exact GP_22 l h22 h23
      · rcases le_total l (503/512:ℝ) with h25 | h25
        · rcases le_total l (499/512:ℝ) with h24 | h24
          · exact GP_23 l h23 h24
          · exact GP_24 l h24 h25
        · rcases le_total l (511/512:ℝ) with h26 | h26
          · exact GP_25 l h25 h26
          · exact GP_26 l h26 hl1


lemma GK_low (l : ℝ) (hl : l ≤ 0) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (3:ℝ) ≤ (1/3:ℝ) ^ (2 * l - 1) := by
    have := Real.rpow_le_rpow_of_exponent_ge (x := (1/3:ℝ)) (by norm_num) (by norm_num) (show 2 * l - 1 ≤ -1 by linarith)
    rwa [Real.rpow_neg_one, (by norm_num : ((1/3:ℝ))⁻¹ = 3)] at this
  have e1 := lb_below (fdec (by norm_num) y1 (by norm_num)) (by norm_num : 1 / (1 + (3:ℝ) * (9:ℝ)) ≤ (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ 27/37 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (37/27:ℝ)) (by norm_num) (show 2 * l - 1 ≤ -1 by linarith)
    rwa [Real.rpow_neg_one, (by norm_num : ((37/27:ℝ))⁻¹ = 27/37)] at this
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (27/37:ℝ) * (9/29:ℝ)))
  have e3 := sq_nonneg (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * ((1/4:ℝ) - 1 / (1 + (3:ℝ) * (9:ℝ))) ^ 2 + (3/22:ℝ) * (1 / (1 + (27/37:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + 0 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GQ_0 (l : ℝ) (ha : (1:ℝ) ≤ l) (hb : l ≤ (33/32:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have e1 := sq_nonneg (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (375171821/268435456:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (375171821/268435456:ℝ) (17/16:ℝ) 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (375171821/268435456:ℝ) * (9/29:ℝ)))
  have y3 : (1297438037/134217728:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1297438037/134217728:ℝ) (1:ℝ) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1297438037/134217728:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ 0 + (3/22:ℝ) * (1 / (1 + (375171821/268435456:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1297438037/134217728:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GQ_1 (l : ℝ) (ha : (33/32:ℝ) ≤ l) (hb : l ≤ (35/32:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (1/3:ℝ) ^ (2 * l - 1) ≤ (5221299/16777216:ℝ) := (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans (ubP (1/3:ℝ) (5221299/16777216:ℝ) (17/16:ℝ) 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e1 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y1 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (5221299/16777216:ℝ) * (9:ℝ)))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (97560713/67108864:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (97560713/67108864:ℝ) (19/16:ℝ) 19 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (97560713/67108864:ℝ) * (9/29:ℝ)))
  have y3 : (1495086853/134217728:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (1495086853/134217728:ℝ) (17/16:ℝ) 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (1495086853/134217728:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (5221299/16777216:ℝ) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (97560713/67108864:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (1495086853/134217728:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GQ_2 (l : ℝ) (ha : (35/32:ℝ) ≤ l) (hb : l ≤ (5/4:ℝ)) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have y1 : (1/3:ℝ) ^ (2 * l - 1) ≤ (36410647/134217728:ℝ) := (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans (ubP (1/3:ℝ) (36410647/134217728:ℝ) (19/16:ℝ) 19 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e1 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y1 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (36410647/134217728:ℝ) * (9:ℝ)))
  have y2 : (37/27:ℝ) ^ (2 * l - 1) ≤ (53827825/33554432:ℝ) := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (ubP (37/27:ℝ) (53827825/33554432:ℝ) (3/2:ℝ) 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have e2 := lb_above (finc (Real.rpow_nonneg (by norm_num) _) y2 (by norm_num)) (by norm_num : (1/4:ℝ) ≤ 1 / (1 + (53827825/33554432:ℝ) * (9/29:ℝ)))
  have y3 : (3970598837/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (3970598837/268435456:ℝ) (19/16:ℝ) 19 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (3970598837/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (36410647/134217728:ℝ) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (53827825/33554432:ℝ) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (3970598837/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GQ_tail (l : ℝ) (hl : (5/4:ℝ) ≤ l) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have e1 := sq_nonneg (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ))
  have e2 := sq_nonneg (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ))
  have y3 : (8067797581/268435456:ℝ) ≤ (29/3:ℝ) ^ (2 * l - 1) := (lbP (29/3:ℝ) (8067797581/268435456:ℝ) (3/2:ℝ) 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e3 := lb_below (fdec (by norm_num) y3 (by norm_num)) (by norm_num : 1 / (1 + (8067797581/268435456:ℝ) * (9/841:ℝ)) ≤ (113/116:ℝ))
  have num : (303/10000:ℝ) ≤ 0 + 0 + (29/44:ℝ) * ((113/116:ℝ) - 1 / (1 + (8067797581/268435456:ℝ) * (9/841:ℝ))) ^ 2 := by norm_num
  linear_combination num + (9/44:ℝ) * e1 + (3/22:ℝ) * e2 + (29/44:ℝ) * e3

lemma GK_high (l : ℝ) (hl : 1 ≤ l) :
    (303/10000:ℝ) ≤ (9/44:ℝ) * (1 / (1 + (1/3:ℝ) ^ (2 * l - 1) * (9:ℝ)) - (1/4:ℝ)) ^ 2 + (3/22:ℝ) * (1 / (1 + (37/27:ℝ) ^ (2 * l - 1) * (9/29:ℝ)) - (1/4:ℝ)) ^ 2 + (29/44:ℝ) * (1 / (1 + (29/3:ℝ) ^ (2 * l - 1) * (9/841:ℝ)) - (113/116:ℝ)) ^ 2 := by
  have hl0 := hl
  rcases le_total l (5/4:ℝ) with hl1 | hl1
  · rcases le_total l (33/32:ℝ) with h1 | h1
    · exact GQ_0 l hl0 h1
    · rcases le_total l (35/32:ℝ) with h2 | h2
      · exact GQ_1 l h1 h2
      · exact GQ_2 l h2 hl1
  · exact GQ_tail l hl1

theorem binRegret_kong_all_ge (l : ℝ) :
    (303/10000:ℝ) ≤ binRegret (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      (1/4) 1 (7/11) (1/4) 1 (1/4) 1 := by
  rw [binRegret_kong_fam]
  rcases le_total l 0 with h | h
  · exact GK_low l h
  · rcases le_total l 1 with h' | h'
    · exact GK_ge l h h'
    · exact GK_high l h'

theorem RegCI_kong_all_ge :
    (((303/10000 : ℝ)) : EReal) ≤
      ⨅ l : ℝ, RegCI.{u} (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) := by
  refine le_iInf fun l => ?_
  have h := binRegret_le_Reg_two.{u} (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (1/4) 1 (by norm_num [IsStatePair]) (7/11) (1/4) 1
    (1/4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr (binRegret_kong_all_ge l)) (le_trans h ?_)
  unfold RegCI Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI) =>
    ((regret (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) J : ℝ) : EReal)) I hI.1

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (((303/10000 : ℝ)) : EReal) ≤
      ⨅ l : ℝ, RegCI.{u} (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) :=
  PriorAgnosticAgg.RegCI_kong_all_ge
