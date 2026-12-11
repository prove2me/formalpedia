-- Prove2me | solution 1 for LL_DecompF6553.LEAF_q9_25
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-11T22:42:53.421206+00:00
-- url     : https://prove2.me/submissions/9b56dcee-3ee3-43b1-9c05-8ce318f803d6

import Mathlib

open Real Finset

namespace LL_DecompF6553_Aux

lemma norm_one_of_pow {w : ℂ} {H : ℕ} (hH : H ≠ 0) (h : w ^ H = -1) : ‖w‖ = 1 := by
  have : ‖w‖ ^ H = 1 := by rw [← norm_pow, h, norm_neg, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hH).1 this

lemma conj_eq_inv {w : ℂ} (hw : ‖w‖ = 1) : (starRingEnd ℂ) w = w⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hw]; simp

lemma neg_one_val {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : χ (-1) ≠ 1) :
    χ (-1) = -1 := by
  have h2 : χ (-1) ^ 2 = 1 := by rw [← map_pow]; simp
  have : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) h
  · exact eq_neg_of_add_eq_zero_left h1

def evalL : List ℤ → ℂ → ℂ
  | [], _ => 0
  | c :: cs, w => (c : ℂ) + w * evalL cs w

lemma norm_evalL_le {w : ℂ} (hw : ‖w‖ = 1) (cs : List ℤ) :
    ‖evalL cs w‖ ≤ ((cs.map (fun c : ℤ => |c|)).sum : ℝ) := by
  induction cs with
  | nil => simp [evalL]
  | cons c cs ih =>
    simp only [evalL, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_abs]
    calc ‖(c : ℂ) + w * evalL cs w‖ ≤ ‖(c : ℂ)‖ + ‖w * evalL cs w‖ := norm_add_le _ _
      _ = |(c : ℝ)| + ‖evalL cs w‖ := by rw [norm_mul, hw, one_mul, Complex.norm_intCast]
      _ ≤ _ := by gcongr

lemma normSq_le_of_evalL {w z : ℂ} {cs : List ℤ} {K : ℝ} (hw : ‖w‖ = 1)
    (key : ((Complex.normSq z : ℝ) : ℂ) = evalL cs w)
    (hK : ((cs.map (fun c : ℤ => |c|)).sum : ℝ) ≤ K) : Complex.normSq z ≤ K := by
  have h1 : Complex.normSq z = ‖evalL cs w‖ := by
    rw [← key, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg z)]
  rw [h1]; exact (norm_evalL_le hw cs).trans hK

lemma norm_le_of_normSq {z : ℂ} {L : ℝ} (hL : 0 ≤ L) (h : Complex.normSq z ≤ L ^ 2) : ‖z‖ ≤ L := by
  rw [Complex.normSq_eq_norm_sq] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg z) hL (by norm_num)).1 h

lemma chi_nonunit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m : ℕ) (h : ¬ m.Coprime q) :
    χ (m : ZMod q) = 0 :=
  χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime])

lemma triv_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤ ((Finset.Icc 1 n).filter (fun m => m.Coprime q)).card := by
  calc ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤ ∑ m ∈ Finset.Icc 1 n, ‖χ (m : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 n, (if m.Coprime q then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum; intro m _
        split_ifs with h
        · exact DirichletCharacter.norm_le_one χ _
        · rw [chi_nonunit χ m h, norm_zero]
    _ = _ := by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma B_ge (x s L lo ll : ℝ) (hlo : 0 ≤ lo) (hx : 0 < x) (hlog : lo ≤ Real.log x) (hll : ll ≤ Real.log (Real.log x))
    (hs : 0 ≤ s) (hs2 : s ^ 2 ≤ x) (hc : 0 ≤ lo / 2 + ll + 17 / 10)
    (hL : L ≤ s / 3.1416 * (lo / 2 + ll + 17 / 10)) :
    L ≤ sqrt x / π * (1 / 2 * Real.log x + Real.log (Real.log x) + 17 / 10) := by
  have hsq : s ≤ sqrt x := Real.le_sqrt_of_sq_le hs2
  have hpi : π < 3.1416 := Real.pi_lt_d4
  have h1 : s / 3.1416 ≤ sqrt x / π := by
    apply div_le_div₀ (Real.sqrt_nonneg _) hsq Real.pi_pos hpi.le
  have h2 : lo / 2 + ll + 17 / 10 ≤ 1 / 2 * Real.log x + Real.log (Real.log x) + 17 / 10 := by linarith
  calc L ≤ s / 3.1416 * (lo / 2 + ll + 17 / 10) := hL
    _ ≤ sqrt x / π * (1 / 2 * Real.log x + Real.log (Real.log x) + 17 / 10) := by
      apply mul_le_mul h1 h2 hc (by positivity)

lemma exp_two_le : Real.exp 2 ≤ 9 := by
  have := Real.exp_one_lt_d9
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]; nlinarith [Real.exp_pos 1]

lemma exp_three_le : Real.exp 3 ≤ 21 := by
  have := Real.exp_one_lt_d9
  have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]; nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]

lemma log_lo9 (x : ℝ) (hx : 9 ≤ x) : 2 ≤ Real.log x ∧ 0.6931471803 ≤ Real.log (Real.log x) := by
  have h2 : 2 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_two_le]
  refine ⟨h2, ?_⟩
  have := Real.log_two_gt_d9
  have : Real.log 2 ≤ Real.log (Real.log x) := Real.log_le_log (by norm_num) h2
  linarith

lemma log_lo21 (x : ℝ) (hx : 21 ≤ x) : 3 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) := by
  have h3 : 3 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_three_le]
  refine ⟨h3, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma cert_11_4 (w : ℂ) (h : w ^ 5 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 8 + w ^ 2) ≤ 8 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 4 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 8 + w ^ 2) : ℝ) : ℂ) = evalL [4, 1, 1, -1, -1] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^35 - w^30 + w^29 + w^28 + w^27 + w^25 - w^24 - w^23 - w^22 - w^20 + w^19 + w^18 + w^17 + w^15 - w^14 - w^13 - w^12 + w^11 - w^10 + w^9 + w^8 - w^6 + 2*w^5 + w^3 - 3) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_11_5 (w : ℂ) (h : w ^ 5 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 8 + w ^ 2 + w ^ 4) ≤ 9 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 4 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 8 + w ^ 2 + w ^ 4) : ℝ) : ℂ) = evalL [5, -1, 1, -1, 1] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^35 + w^31 - w^30 + w^29 + w^28 + w^27 - w^26 + w^25 - w^24 - w^23 - w^22 + w^21 - w^20 + 2*w^19 + w^18 + w^17 - w^16 + 2*w^15 - 2*w^14 + 3*w^11 - 2*w^10 + 2*w^9 - 3*w^6 + 3*w^5 - w^4 + w^3 + 2*w - 4) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_13_4 (w : ℂ) (h : w ^ 6 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 4 + w ^ 2) ≤ 10 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 5 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 4 + w ^ 2) : ℝ) : ℂ) = evalL [4, 2, 1, 0, -1, -2] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^18 + w^16 + w^15 + w^14 - w^12 - w^10 - w^9 + 2*w^6 + w^5 + 2*w^4 - w - 3) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_13_5 (w : ℂ) (h : w ^ 6 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 4 + w ^ 2 + w ^ 9) ≤ 5 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 5 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 4 + w ^ 2 + w ^ 9) : ℝ) : ℂ) = evalL [5] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (-w^48 - w^43 + w^42 - w^41 - w^40 - w^39 + w^37 - w^36 + w^35 + w^34 + w^33 - w^31 + w^30 - w^29 - w^28 - w^27 + w^25 - w^24 + 2*w^23 + w^22 + w^21 - w^19 + 2*w^18 - 2*w^17 + w^14 + 2*w^13 - 2*w^12 + 2*w^11 - w^8 - 2*w^7 + 3*w^6 - w^5 + w^4 + w^2 + w - 4) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_13_6 (w : ℂ) (h : w ^ 6 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 4 + w ^ 2 + w ^ 9 + w ^ 5) ≤ 10 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 5 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 4 + w ^ 2 + w ^ 9 + w ^ 5) : ℝ) : ℂ) = evalL [6, 0, -2, 0, 2] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (-w^48 - w^44 - w^43 + w^42 - w^41 - w^40 - w^39 + w^38 + w^37 - w^36 + w^35 + w^34 + w^33 - w^32 - w^31 + w^30 - w^29 - 2*w^28 - w^27 + w^26 + w^25 - 2*w^24 + w^23 + 2*w^22 - 2*w^20 - w^19 + 3*w^18 - w^17 - w^16 + w^15 + 3*w^14 + 2*w^13 - 3*w^12 + w^11 + w^10 - 3*w^8 - 2*w^7 + 4*w^6 - w^4 + 3*w^2 + w - 5) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_17_5 (w : ℂ) (h : w ^ 8 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5) ≤ 13 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 7 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5) : ℝ) : ℂ) = evalL [5, -1, 2, -1, 0, 1, -2, 1] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^104 + w^102 - w^96 + w^95 - w^94 + w^91 + 2*w^90 + 2*w^88 - w^87 + w^86 - w^83 - 2*w^82 + w^81 - 2*w^80 + w^79 - w^78 + w^77 + w^76 + w^75 + 2*w^74 - w^73 + 2*w^72 - w^71 + w^70 - w^69 - w^68 - w^67 - 2*w^66 + w^65 - 2*w^64 + w^63 - w^62 + w^61 + w^60 + w^59 + 2*w^58 - w^57 + 2*w^56 - w^55 + w^54 - w^53 - w^52 - w^51 - 2*w^50 + w^49 - 2*w^48 + w^47 - w^46 + w^45 + w^44 + w^43 + 2*w^42 - 2*w^41 + 2*w^40 - 2*w^39 + w^38 - w^37 - w^36 - w^35 - 2*w^34 + 2*w^33 - 3*w^32 + 2*w^31 - w^30 + w^29 + 2*w^26 - 2*w^25 + 3*w^24 - 2*w^23 + w^22 - w^21 - 2*w^18 + 2*w^17 - 3*w^16 + 2*w^15 - w^14 - w^11 + 2*w^10 - 2*w^9 + 3*w^8 - 2*w^7 + 2*w^6 + w^3 - 2*w^2 + 2*w - 4) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_17_6 (w : ℂ) (h : w ^ 8 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5 + w ^ 15) ≤ 12 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 7 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5 + w ^ 15) : ℝ) : ℂ) = evalL [6, 1, 2, 0, 0, 0, -2, -1] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (-w^112 - w^111 - w^109 + w^105 + 2*w^104 + w^103 + w^101 - w^98 - 2*w^97 - 2*w^96 - w^93 + 2*w^91 + 3*w^90 + 2*w^89 + 3*w^88 + w^85 - 2*w^83 - 3*w^82 - w^81 - 3*w^80 + w^76 + 2*w^75 + 3*w^74 + w^73 + 3*w^72 - w^68 - 2*w^67 - 3*w^66 - w^65 - 3*w^64 + w^60 + 2*w^59 + 3*w^58 + w^57 + 3*w^56 - w^52 - 2*w^51 - 3*w^50 - w^49 - 3*w^48 + w^44 + 2*w^43 + 2*w^42 + 3*w^40 - w^39 - w^36 - 2*w^35 - 2*w^34 - 4*w^32 + w^31 + w^27 + 2*w^26 + 4*w^24 - w^23 - w^19 - 2*w^18 - 4*w^16 + w^15 - w^14 - w^13 + 2*w^10 + 4*w^8 + 2*w^6 + w^5 - 2*w^2 - 5) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_17_7 (w : ℂ) (h : w ^ 8 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5 + w ^ 15 + w ^ 11) ≤ 11 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 7 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5 + w ^ 15 + w ^ 11) : ℝ) : ℂ) = evalL [7, 2, 0, 0, 0, 0, 0, -2] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (-w^112 - w^111 - w^109 - w^108 + w^105 + 2*w^104 + w^103 + 2*w^101 + w^100 - w^98 - 2*w^97 - 2*w^96 - 2*w^93 - w^92 + 2*w^91 + 3*w^90 + 2*w^89 + 3*w^88 + w^87 + 2*w^85 - 3*w^83 - 3*w^82 - 2*w^81 - 4*w^80 - w^79 - w^77 + w^76 + 3*w^75 + 2*w^74 + 2*w^73 + 4*w^72 + w^71 - w^70 - w^68 - 3*w^67 - 2*w^66 - 2*w^65 - 4*w^64 - w^63 + w^62 + w^60 + 3*w^59 + 2*w^58 + 2*w^57 + 4*w^56 + w^55 - w^54 - w^52 - 3*w^51 - 2*w^50 - 2*w^49 - 4*w^48 - w^47 + w^46 + w^44 + 3*w^43 + w^42 + w^41 + 4*w^40 - 2*w^38 - w^36 - 3*w^35 - w^34 - w^33 - 5*w^32 + 2*w^30 + 2*w^27 + w^26 + w^25 + 5*w^24 - 2*w^22 - 2*w^19 - w^18 - w^17 - 5*w^16 + w^14 - w^13 + w^11 + w^9 + 5*w^8 + w^7 + w^5 - w - 6) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_17_8 (w : ℂ) (h : w ^ 8 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5 + w ^ 15 + w ^ 11 + w ^ 10) ≤ 16 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 7 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5 + w ^ 15 + w ^ 11 + w ^ 10) : ℝ) : ℂ) = evalL [8, 2, 0, -2, 0, 2, 0, -2] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (-w^112 - w^111 - w^109 - w^108 - w^107 + w^105 + 2*w^104 + w^103 + 2*w^101 + 2*w^100 + w^99 - w^98 - 2*w^97 - 2*w^96 - 2*w^93 - 2*w^92 + w^91 + 3*w^90 + 2*w^89 + 3*w^88 + w^87 + w^86 + 2*w^85 + w^84 - 2*w^83 - 3*w^82 - 2*w^81 - 4*w^80 - 2*w^79 - w^78 + w^76 + 2*w^75 + 3*w^74 + 3*w^73 + 5*w^72 + 2*w^71 - w^69 - w^68 - w^67 - 3*w^66 - 3*w^65 - 5*w^64 - w^63 + w^62 + w^61 + w^60 + w^59 + 3*w^58 + 3*w^57 + 5*w^56 + w^55 - w^54 - w^53 - w^52 - w^51 - 3*w^50 - 3*w^49 - 5*w^48 - w^47 + w^46 + w^45 + w^44 + w^43 + 2*w^42 + 2*w^41 + 5*w^40 - 2*w^38 - 2*w^37 - w^36 - w^35 - 2*w^34 - 2*w^33 - 6*w^32 + 2*w^30 + 2*w^29 + 2*w^26 + 2*w^25 + 6*w^24 - 2*w^22 - 2*w^21 - 2*w^18 - 2*w^17 - 6*w^16 + w^14 + w^13 - w^11 + w^10 + w^9 + 6*w^8 + w^7 - w^5 + 2*w^3 - w - 7) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_19_5 (w : ℂ) (h : w ^ 9 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16) ≤ 13 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 8 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16) : ℝ) : ℂ) = evalL [5, 2, 1, 1, 0, 0, -1, -1, -2] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^135 + w^132 - w^126 - w^123 + w^121 + w^120 + w^119 + w^117 + w^114 - w^112 - 2*w^111 - w^110 - 2*w^108 - w^105 + w^103 + 2*w^102 + w^101 + 2*w^99 - w^97 - w^95 - w^94 - 2*w^93 - w^92 - 2*w^90 + w^88 + w^86 + w^85 + 2*w^84 + w^83 + 2*w^81 - w^79 - w^77 - w^76 - 2*w^75 - w^74 - 2*w^72 + w^70 + w^68 + w^67 + 2*w^66 + w^65 + 2*w^63 - w^61 - w^59 - w^58 - 2*w^57 - w^56 - 2*w^54 + w^52 + w^50 + w^49 + 2*w^48 + w^47 + 2*w^45 - w^43 - w^41 - w^40 - 2*w^39 - w^38 - 2*w^36 + w^34 + w^32 + w^31 + 2*w^30 + w^29 + 2*w^27 - w^25 - w^22 - 2*w^21 - 2*w^18 + w^16 - w^15 + w^13 + w^12 + 3*w^9 + w^8 + w^7 + w^6 - w^3 - w - 4) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_19_6 (w : ℂ) (h : w ^ 9 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14) ≤ 16 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 8 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14) : ℝ) : ℂ) = evalL [6, 3, 2, 0, 0, 0, 0, -2, -3] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^135 + w^133 + w^132 - w^126 - w^124 - w^123 + w^121 + w^120 + 2*w^119 + 2*w^117 + w^116 + w^115 + w^114 - w^112 - 2*w^111 - 2*w^110 - w^109 - 3*w^108 - w^107 - w^106 + w^104 + 2*w^103 + 2*w^102 + 2*w^101 + w^100 + 3*w^99 + w^98 - w^96 - 2*w^95 - 2*w^94 - 2*w^93 - 2*w^92 - w^91 - 3*w^90 - w^89 + w^87 + 2*w^86 + 2*w^85 + 2*w^84 + 2*w^83 + w^82 + 3*w^81 + w^80 - w^78 - 2*w^77 - 2*w^76 - 2*w^75 - 2*w^74 - w^73 - 3*w^72 - w^71 + w^69 + 2*w^68 + 2*w^67 + 2*w^66 + 2*w^65 + w^64 + 3*w^63 + w^62 - w^60 - 2*w^59 - 2*w^58 - 2*w^57 - 2*w^56 - w^55 - 3*w^54 - w^53 + w^51 + 2*w^50 + 2*w^49 + 2*w^48 + 2*w^47 + w^46 + 3*w^45 + w^44 - w^42 - 2*w^41 - 2*w^40 - 2*w^39 - 2*w^38 - w^37 - 3*w^36 - w^35 + w^33 + 2*w^32 + 2*w^31 + 2*w^30 + 2*w^29 + w^28 + 3*w^27 + w^26 - w^24 - w^23 - 2*w^22 - w^21 - w^20 - w^19 - 3*w^18 - w^17 + w^14 + w^13 + w^11 + w^10 + 4*w^9 + 2*w^8 + 2*w^7 - w^2 - 2*w - 5) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_19_7 (w : ℂ) (h : w ^ 9 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14 + w ^ 6) ≤ 13 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 8 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14 + w ^ 6) : ℝ) : ℂ) = evalL [7, 1, 1, -1, 0, 0, 1, -1, -1] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^135 + w^133 + w^132 - w^126 + w^125 - w^124 - w^123 + w^121 + w^120 + 2*w^119 + 2*w^117 + w^115 + w^114 - w^112 - 2*w^111 - 2*w^110 - 3*w^108 - w^106 + w^104 + 2*w^103 + 2*w^102 + w^101 + 3*w^99 - w^96 - 2*w^95 - 2*w^94 - 2*w^93 - w^92 - 3*w^90 + w^87 + 2*w^86 + 2*w^85 + 2*w^84 + w^83 + 3*w^81 - w^78 - 2*w^77 - 2*w^76 - 2*w^75 - w^74 - 3*w^72 + w^69 + 2*w^68 + 2*w^67 + 2*w^66 + w^65 + 3*w^63 - w^60 - 2*w^59 - 2*w^58 - 2*w^57 - w^56 + w^55 - 3*w^54 + w^53 + w^52 + w^51 + 2*w^50 + 2*w^49 + 2*w^48 + w^47 - w^46 + 4*w^45 - w^44 - w^43 - w^42 - w^41 - w^40 - w^39 - w^38 + w^37 - 4*w^36 + w^35 + w^34 + w^33 + w^32 + w^31 + w^30 + w^29 - w^28 + 4*w^27 - w^26 - w^25 - w^24 - w^22 + w^19 - 4*w^18 + w^17 + w^16 + w^13 - w^12 - w^10 + 5*w^9 + w^7 + w^3 - 6) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_19_8 (w : ℂ) (h : w ^ 9 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14 + w ^ 6 + w ^ 3) ≤ 16 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 8 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14 + w ^ 6 + w ^ 3) : ℝ) : ℂ) = evalL [8, 1, 1, 1, -1, 1, -1, -1, -1] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^135 + w^133 + w^132 - w^126 + w^125 - w^124 - w^123 + w^122 + w^121 + w^120 + 2*w^119 + 2*w^117 + w^115 + w^114 - w^113 - w^112 - 2*w^111 - 2*w^110 - 3*w^108 + 2*w^104 + 2*w^103 + 2*w^102 + w^101 + 3*w^99 - w^98 - w^97 - w^96 - 3*w^95 - 2*w^94 - 2*w^93 - w^92 - 3*w^90 + w^89 + w^88 + w^87 + 3*w^86 + 2*w^85 + 2*w^84 + w^83 + 3*w^81 - w^80 - w^79 - w^78 - 3*w^77 - 2*w^76 - 2*w^75 - w^74 - 3*w^72 + w^71 + w^70 + w^69 + 3*w^68 + 2*w^67 + 2*w^66 + w^65 + 3*w^63 - w^62 - w^61 - w^60 - 3*w^59 - 2*w^58 - 2*w^57 - w^56 + w^55 - 3*w^54 + 2*w^53 + 2*w^52 + w^51 + 3*w^50 + 2*w^49 + 2*w^48 + w^47 - w^46 + 4*w^45 - 2*w^44 - 2*w^43 - 2*w^41 - w^40 - w^39 - w^38 + w^37 - 4*w^36 + 2*w^35 + 2*w^34 + 2*w^32 + w^30 - 2*w^28 + 4*w^27 - 2*w^26 - 2*w^25 - w^23 - w^21 + w^20 + 2*w^19 - 5*w^18 + w^17 + w^16 - 2*w^15 + w^14 - w^11 - w^10 + 6*w^9 + w^7 + 2*w^6 - w^5 + w^4 - 7) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_19_9 (w : ℂ) (h : w ^ 9 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14 + w ^ 6 + w ^ 3 + w ^ 8) ≤ 21 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 8 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14 + w ^ 6 + w ^ 3 + w ^ 8) : ℝ) : ℂ) = evalL [9, -1, 1, -1, -3, 3, 1, -1, 1] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^135 + w^133 + w^132 + w^127 - w^126 + w^125 - w^124 - w^123 + w^122 + w^121 + w^120 + 2*w^119 - w^118 + 2*w^117 + w^115 + w^114 - w^113 - w^112 - w^111 - 2*w^110 + w^109 - 3*w^108 + 2*w^104 + w^103 + w^102 + w^101 - w^100 + 3*w^99 - w^98 - w^97 - w^96 - 3*w^95 - w^94 - w^93 - w^92 + w^91 - 3*w^90 + w^89 + w^88 + w^87 + 3*w^86 + w^85 + w^84 + w^83 - w^82 + 3*w^81 - w^80 - w^79 - w^78 - 3*w^77 - w^76 - w^75 - w^74 + w^73 - 3*w^72 + 2*w^71 + w^70 + 2*w^69 + 4*w^68 + w^67 + w^66 + w^65 - w^64 + 4*w^63 - 2*w^62 - 2*w^60 - 4*w^59 + 3*w^55 - 4*w^54 + 3*w^53 + w^52 + 2*w^51 + 4*w^50 + w^47 - 3*w^46 + 5*w^45 - 3*w^44 - w^43 - w^42 - 3*w^41 + w^40 + w^39 - w^38 + 3*w^37 - 5*w^36 + 3*w^35 + w^34 + w^33 + 3*w^32 - 2*w^31 - w^30 - 4*w^28 + 5*w^27 - 3*w^26 - w^25 - w^24 - 3*w^23 + 2*w^22 + w^21 + w^20 + 4*w^19 - 6*w^18 + 2*w^17 + 3*w^14 - 2*w^13 - 2*w^12 - w^11 - 3*w^10 + 7*w^9 - w^8 + w^7 - 3*w^5 + 3*w^4 + 2*w^3 + 2*w - 8) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_23_6 (w : ℂ) (h : w ^ 11 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18) ≤ 20 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 10 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18) : ℝ) : ℂ) = evalL [6, 1, 3, -1, 1, -1, 1, -1, 1, -3, -1] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^187 + w^185 - w^176 - w^174 + w^173 + w^171 + w^170 + w^169 + w^167 + 2*w^165 + w^163 - w^162 - w^160 - w^159 - w^158 - w^156 - 2*w^154 + w^153 - w^152 + 2*w^151 + w^150 + 2*w^149 + w^148 + w^147 + w^145 + 2*w^143 - w^142 + w^141 - 2*w^140 - w^139 - 2*w^138 - w^137 - w^136 - w^134 - 2*w^132 + w^131 - w^130 + 2*w^129 + w^128 + 2*w^127 + w^126 + w^125 + w^123 + 2*w^121 - w^120 + w^119 - 2*w^118 - w^117 - 2*w^116 - w^115 - w^114 - w^112 - 2*w^110 + w^109 - w^108 + 2*w^107 + w^106 + 2*w^105 + w^104 + w^103 + w^101 + 2*w^99 - w^98 + w^97 - 2*w^96 - w^95 - 2*w^94 - w^93 - w^92 - w^90 - 2*w^88 + w^87 - w^86 + 2*w^85 + w^84 + 2*w^83 + w^82 + w^81 + w^79 + 2*w^77 - w^76 + w^75 - 2*w^74 - w^73 - 2*w^72 - w^71 - w^70 - w^68 - 2*w^66 + w^65 - w^64 + 2*w^63 + w^62 + 2*w^61 + w^60 + w^59 + w^57 + 2*w^55 - w^54 + w^53 - 2*w^52 - w^51 - 2*w^50 - w^49 - w^48 + w^47 - w^46 + w^45 - 2*w^44 + w^43 - w^42 + 2*w^41 + w^40 + 2*w^39 + w^38 + w^37 - w^36 + w^35 - w^34 + 3*w^33 - w^32 + 2*w^31 - w^30 - 2*w^28 - w^26 + 2*w^25 - w^24 + w^23 - 3*w^22 + w^21 - 2*w^20 + w^19 + w^17 - 2*w^14 + 2*w^13 - w^12 + 4*w^11 + 3*w^9 - w^8 + w^7 - w^6 + w^5 + w^3 - 2*w^2 - 5) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_23_7 (w : ℂ) (h : w ^ 11 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19) ≤ 21 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 10 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19) : ℝ) : ℂ) = evalL [7, 2, 3, 1, 1, 0, 0, -1, -1, -3, -2] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (-w^198 - w^197 - w^195 + w^188 + 2*w^187 + w^186 + w^185 + w^184 - w^183 - w^181 - w^180 - w^179 - w^177 - 2*w^176 - w^175 - w^174 + w^172 + w^171 + 2*w^170 + 2*w^169 + 2*w^168 + w^167 + w^166 + 3*w^165 + w^164 + w^163 - w^161 - w^160 - 2*w^159 - 2*w^158 - 2*w^157 - w^156 - w^155 - 3*w^154 - w^152 + w^151 + 2*w^150 + 2*w^149 + 2*w^148 + 2*w^147 + 2*w^146 + w^145 + w^144 + 3*w^143 + w^141 - w^140 - 2*w^139 - 2*w^138 - 2*w^137 - 2*w^136 - 2*w^135 - w^134 - w^133 - 3*w^132 - w^130 + w^129 + 2*w^128 + 2*w^127 + 2*w^126 + 2*w^125 + 2*w^124 + w^123 + w^122 + 3*w^121 + w^119 - w^118 - 2*w^117 - 2*w^116 - 2*w^115 - 2*w^114 - 2*w^113 - w^112 - w^111 - 3*w^110 - w^108 + w^107 + 2*w^106 + 2*w^105 + 2*w^104 + 2*w^103 + 2*w^102 + w^101 + w^100 + 3*w^99 + w^97 - w^96 - 2*w^95 - 2*w^94 - 2*w^93 - 2*w^92 - 2*w^91 - w^90 - w^89 - 3*w^88 - w^86 + w^85 + 2*w^84 + 2*w^83 + 2*w^82 + 2*w^81 + 2*w^80 + w^79 + w^78 + 3*w^77 + w^75 - w^74 - 2*w^73 - 2*w^72 - 2*w^71 - 2*w^70 - 2*w^69 - w^68 - w^67 - 3*w^66 - w^64 + w^63 + 2*w^62 + 2*w^61 + 2*w^60 + 2*w^59 + 2*w^58 + w^57 + w^56 + 3*w^55 + w^53 - w^52 - 2*w^51 - 2*w^50 - 2*w^49 - w^48 - w^47 - w^46 - 3*w^44 - w^42 + w^41 + 2*w^40 + 2*w^39 + 2*w^38 + w^37 + w^36 + w^35 + 4*w^33 + 2*w^31 - w^29 - w^28 - w^27 - w^26 - w^24 - 4*w^22 - 2*w^20 + w^16 + 2*w^13 + 5*w^11 + w^10 + 3*w^9 + w^8 + w^7 - w^3 - 2*w^2 - w - 6) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_23_8 (w : ℂ) (h : w ^ 11 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6) ≤ 20 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 10 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6) : ℝ) : ℂ) = evalL [8, 0, 3, 1, 2, 0, 0, -2, -1, -3] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (-w^198 - w^197 - w^195 + w^188 + 2*w^187 + w^186 + w^184 - w^183 - w^181 - w^180 - w^179 - w^177 - 2*w^176 + w^172 + w^171 + 2*w^170 + 2*w^169 + 2*w^168 + w^167 + w^166 + 3*w^165 - w^161 - w^160 - 2*w^159 - 2*w^158 - 2*w^157 - w^156 - 3*w^154 + w^153 + w^151 + 2*w^150 + 2*w^149 + 2*w^148 + 2*w^147 + 2*w^146 + w^145 + 3*w^143 - w^142 - w^140 - 2*w^139 - 2*w^138 - 2*w^137 - 2*w^136 - 2*w^135 - w^134 - 3*w^132 + w^131 + w^129 + 2*w^128 + 2*w^127 + 2*w^126 + 2*w^125 + 2*w^124 + w^123 + 3*w^121 - w^120 - w^118 - 2*w^117 - 2*w^116 - 2*w^115 - 2*w^114 - 2*w^113 - w^112 - 3*w^110 + w^109 + w^107 + 2*w^106 + 2*w^105 + 2*w^104 + 2*w^103 + 2*w^102 + w^101 + 3*w^99 - w^98 - w^96 - 2*w^95 - 2*w^94 - 2*w^93 - 2*w^92 - 2*w^91 - w^90 - 3*w^88 + w^87 + w^85 + 2*w^84 + 2*w^83 + 2*w^82 + 2*w^81 + 2*w^80 + w^79 + 3*w^77 - w^76 - w^74 - 2*w^73 - 2*w^72 - 2*w^71 - 2*w^70 - 2*w^69 + w^67 - 3*w^66 + 2*w^65 + w^63 + 2*w^62 + 2*w^61 + 2*w^60 + 2*w^59 + 2*w^58 - w^56 + 4*w^55 - 2*w^54 + w^53 - w^52 - w^51 - w^50 - w^49 - w^48 - w^47 + 2*w^45 - 4*w^44 + 2*w^43 - w^42 + w^41 + w^40 + w^39 + w^38 + w^37 + w^36 + w^35 - 2*w^34 + 5*w^33 - 2*w^32 + 2*w^31 - w^26 - w^24 + 2*w^23 - 5*w^22 + 2*w^21 - 2*w^20 - w^18 - w^17 + w^15 + 2*w^13 - 2*w^12 + 6*w^11 - w^10 + 3*w^9 + w^8 + 2*w^7 + w^6 - w^4 - w^3 - 2*w^2 + w - 7) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_23_9 (w : ℂ) (h : w ^ 11 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6 + w ^ 10) ≤ 25 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 10 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6 + w ^ 10) : ℝ) : ℂ) = evalL [9, -1, 1, -1, 3, -2, 2, -3, 1, -1, 1] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (-w^198 - w^197 - w^195 - w^189 + w^188 + 2*w^187 + w^186 + w^184 - w^183 - w^181 - w^180 + w^178 - w^177 - 2*w^176 + w^172 + w^171 + 2*w^170 + 2*w^169 + w^168 + w^166 + 3*w^165 - w^161 - w^160 - w^159 - 2*w^158 - w^157 - 3*w^154 + w^153 + w^151 + 2*w^150 + 2*w^149 + w^148 + 2*w^147 + w^146 + 3*w^143 - w^142 - w^140 - 2*w^139 - 2*w^138 - w^137 - 2*w^136 - w^135 - 3*w^132 + w^131 + w^129 + 2*w^128 + 2*w^127 + w^126 + 2*w^125 + w^124 + 3*w^121 - w^120 - w^118 - 2*w^117 - 2*w^116 - w^115 - 2*w^114 - w^113 - 3*w^110 + w^109 + w^108 + 2*w^107 + 2*w^106 + 3*w^105 + w^104 + 2*w^103 + w^102 + 4*w^99 - w^98 - w^97 - 2*w^96 - w^95 - 3*w^94 - 2*w^92 + w^90 + w^89 - 4*w^88 + w^87 + w^86 + 2*w^85 + w^84 + 3*w^83 + 2*w^81 - w^79 - w^78 + 4*w^77 - w^76 - w^75 - 2*w^74 - w^73 - 3*w^72 - 2*w^70 + 2*w^68 + 2*w^67 - 4*w^66 + 2*w^65 + w^64 + 2*w^63 + w^62 + 3*w^61 + 3*w^59 - 2*w^57 - 2*w^56 + 5*w^55 - 2*w^54 - 2*w^52 - 2*w^50 + w^49 - 2*w^48 + w^47 + 2*w^46 + 3*w^45 - 5*w^44 + 2*w^43 + 2*w^41 + 3*w^39 - w^38 + 2*w^37 - w^36 - w^35 - 3*w^34 + 6*w^33 - 2*w^32 + w^31 - w^30 + w^29 - 2*w^28 + 2*w^27 - 2*w^26 + 2*w^25 + w^24 + 3*w^23 - 6*w^22 + 2*w^21 - w^20 + 2*w^19 - 2*w^18 + w^17 - 2*w^16 + 2*w^15 - 2*w^14 - 3*w^12 + 7*w^11 - w^10 + w^9 - w^8 + 3*w^7 - w^6 + 2*w^5 - 2*w^4 + w^3 + 2*w - 8) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_23_10 (w : ℂ) (h : w ^ 11 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6 + w ^ 10 + w ^ 3) ≤ 24 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 10 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6 + w ^ 10 + w ^ 3) : ℝ) : ℂ) = evalL [10, 1, 1, 1, 1, -3, 3, -1, -1, -1, -1] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (-w^198 - w^197 - w^195 - w^189 + w^188 + 2*w^187 + w^186 + w^184 - w^183 - w^182 - w^181 - w^180 + w^178 - w^177 - 2*w^176 + 2*w^172 + 2*w^171 + 2*w^170 + 2*w^169 + w^168 + w^166 + 3*w^165 - 2*w^161 - 2*w^160 - w^159 - 2*w^158 - w^157 - 3*w^154 + w^153 + w^152 + w^151 + 3*w^150 + 3*w^149 + w^148 + 2*w^147 + w^146 + 3*w^143 - w^142 - w^141 - w^140 - 3*w^139 - 3*w^138 - w^137 - 2*w^136 - w^135 - 3*w^132 + w^131 + w^130 + w^129 + 3*w^128 + 3*w^127 + w^126 + 2*w^125 + w^124 + 3*w^121 - w^120 - w^119 - w^118 - 3*w^117 - 3*w^116 - w^115 - 2*w^114 - w^113 - 3*w^110 + w^109 + 2*w^108 + 2*w^107 + 3*w^106 + 4*w^105 + w^104 + 2*w^103 + w^102 + 4*w^99 - w^98 - 2*w^97 - 2*w^96 - 2*w^95 - 4*w^94 - w^92 + w^90 + w^89 - 4*w^88 + w^87 + 2*w^86 + 2*w^85 + 2*w^84 + 4*w^83 + w^81 - w^79 - w^78 + 4*w^77 - w^76 - 2*w^75 - 2*w^74 - 2*w^73 - 4*w^72 - w^70 + 2*w^68 + 2*w^67 - 4*w^66 + 2*w^65 + 2*w^64 + 2*w^63 + 2*w^62 + 4*w^61 + 2*w^59 - 2*w^57 - 2*w^56 + 5*w^55 - 2*w^54 - w^53 - w^52 - w^51 - 3*w^50 + w^49 - w^48 + w^47 + 2*w^46 + 3*w^45 - 5*w^44 + 2*w^43 + w^42 + w^41 + w^40 + 4*w^39 - 2*w^38 - w^36 - 2*w^35 - 3*w^34 + 6*w^33 - w^32 - w^29 - 3*w^28 + 3*w^27 + w^25 + 2*w^24 + 2*w^23 - 7*w^22 - w^20 + 2*w^17 - 3*w^16 - w^14 - w^13 - w^12 + 8*w^11 + w^10 + w^9 + w^8 + w^7 - 2*w^6 + 3*w^5 - 9) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_23_11 (w : ℂ) (h : w ^ 11 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6 + w ^ 10 + w ^ 3 + w ^ 9) ≤ 25 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 10 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6 + w ^ 10 + w ^ 3 + w ^ 9) : ℝ) : ℂ) = evalL [11, 1, -1, 1, -1, -3, 3, 1, -1, 1, -1] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (-w^198 - w^197 - w^195 - w^189 + 2*w^187 + w^186 + w^184 - w^183 - w^182 - w^181 - w^180 + 2*w^178 - 2*w^176 + 2*w^172 + 2*w^171 + 2*w^170 + 2*w^169 + w^168 - w^167 + 3*w^165 - 2*w^161 - 2*w^160 - w^159 - w^158 - w^157 + w^156 + w^155 - 3*w^154 + w^153 + w^152 + w^151 + 3*w^150 + 3*w^149 + w^148 + w^147 + w^146 - w^145 - w^144 + 3*w^143 - w^142 - w^141 - w^140 - 3*w^139 - 3*w^138 - w^137 - w^136 - w^135 + w^134 + w^133 - 3*w^132 + w^131 + w^130 + w^129 + 3*w^128 + 3*w^127 + w^126 + w^125 + w^124 - w^123 - w^122 + 3*w^121 - w^120 - w^119 - w^118 - 3*w^117 - 3*w^116 - w^115 - w^114 - w^113 + w^112 + w^111 - 3*w^110 + w^109 + 2*w^108 + 2*w^107 + 3*w^106 + 4*w^105 + w^104 + w^103 + w^102 - w^101 - w^100 + 4*w^99 - w^98 - 3*w^97 - 2*w^96 - 3*w^95 - 4*w^94 + 2*w^90 + w^89 - 5*w^88 + w^87 + 3*w^86 + w^85 + 3*w^84 + 3*w^83 - w^82 - w^81 - w^80 - 3*w^79 - w^78 + 5*w^77 - w^76 - 3*w^75 - w^74 - 3*w^73 - 3*w^72 + w^71 + w^70 + w^69 + 4*w^68 + 2*w^67 - 5*w^66 + 2*w^65 + 3*w^64 + w^63 + 3*w^62 + 3*w^61 - w^60 - 4*w^57 - 2*w^56 + 6*w^55 - 2*w^54 - 2*w^53 - 2*w^51 - 2*w^50 + 2*w^49 + w^48 + w^47 + 4*w^46 + 3*w^45 - 6*w^44 + 2*w^43 + 2*w^42 + 2*w^40 + 3*w^39 - 2*w^38 - 2*w^37 - w^36 - 4*w^35 - 3*w^34 + 7*w^33 - w^32 - w^31 + w^30 - 2*w^29 - 3*w^28 + 3*w^27 + 2*w^26 + w^25 + 4*w^24 + 2*w^23 - 8*w^22 - w^19 + 2*w^18 + 2*w^17 - 3*w^16 - 2*w^15 - w^14 - 3*w^13 - w^12 + 9*w^11 + w^10 + w^8 - w^7 - 2*w^6 + 3*w^5 + 2*w^4 + 2*w^2 - 10) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_25_7 (w : ℂ) (h : w ^ 10 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5) ≤ 16 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 9 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5) : ℝ) : ℂ) = evalL [6, 3, 1, 0, -1, 0, 1, 0, -1, -3] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^70 + w^69 + w^67 + w^64 + w^63 + w^62 - w^61 - 2*w^60 - w^59 - w^58 - w^57 - w^55 - 2*w^54 - 2*w^53 - w^52 + w^51 + 2*w^50 + w^49 + w^48 + w^47 + w^45 + 2*w^44 + w^43 - w^41 - 3*w^40 - w^39 - w^38 - 2*w^37 - w^36 - 2*w^35 - 2*w^34 - w^33 + w^31 + 3*w^30 + w^29 + w^28 + 2*w^27 + w^26 + 2*w^25 + 2*w^24 + w^23 - w^21 - 3*w^20 - w^19 - w^18 - 2*w^17 - w^15 - 2*w^14 + w^11 + 4*w^10 + 2*w^9 + 2*w^8 + w^7 - w^6 + w^5 + w^4 - 2*w - 5) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_25_8 (w : ℂ) (h : w ^ 10 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3) ≤ 23 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 9 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3) : ℝ) : ℂ) = evalL [7, 4, 3, 1, 0, 0, 0, -1, -3, -4] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^70 + w^69 + w^67 + w^65 + w^64 + w^63 + w^62 - w^61 - 2*w^60 - w^59 - w^58 - w^57 - w^56 - 2*w^55 - 2*w^54 - 2*w^53 - w^52 + w^51 + 2*w^50 + w^49 + w^48 + w^47 + w^46 + 2*w^45 + 2*w^44 + w^43 - w^41 - 3*w^40 - w^39 - 2*w^38 - 2*w^37 - 2*w^36 - 3*w^35 - 2*w^34 - w^33 + w^31 + 3*w^30 + w^29 + 2*w^28 + 2*w^27 + 2*w^26 + 2*w^25 + w^24 + w^23 - w^22 - w^21 - 4*w^20 - 2*w^19 - 3*w^18 - 3*w^17 - w^16 - w^15 - w^14 + w^12 + 2*w^11 + 5*w^10 + 3*w^9 + 4*w^8 + 2*w^7 + w^5 - 2*w^2 - 3*w - 6) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_25_9 (w : ℂ) (h : w ^ 10 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14) ≤ 22 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 9 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14) : ℝ) : ℂ) = evalL [8, 2, 2, -1, -2, 0, 2, 1, -2, -2] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^130 + w^124 + w^123 + w^121 - w^120 + w^119 + w^118 + w^117 + w^116 - w^114 - w^113 - w^111 + w^110 - w^109 - w^108 - w^107 - w^106 + w^104 + w^103 + w^101 - w^100 + w^99 + w^98 + w^97 + w^96 - w^94 - w^93 - w^91 + w^90 - w^89 - w^88 - w^87 - w^86 + w^84 + w^83 + w^81 - w^80 + w^79 + w^78 + w^77 + 2*w^76 - w^74 - w^73 - w^71 + 2*w^70 - w^68 - w^67 - 2*w^66 + w^65 + 2*w^64 + 2*w^63 + w^62 - 3*w^60 + w^57 + w^56 - 2*w^55 - 3*w^54 - 3*w^53 - w^52 + 3*w^50 - w^49 - w^47 - w^46 + 2*w^45 + 3*w^44 + 2*w^43 - 4*w^40 + w^39 - w^38 - 3*w^35 - 3*w^34 - 2*w^33 - w^31 + 4*w^30 - w^29 + w^28 + 2*w^25 + 2*w^24 + 2*w^23 + w^21 - 5*w^20 - 2*w^18 - w^17 + w^16 - w^15 - 2*w^14 - 2*w^13 + 6*w^10 + w^9 + 3*w^8 - 2*w^6 + w^5 + 2*w^4 + 2*w^3 - w^2 - w - 7) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_25_10 (w : ℂ) (h : w ^ 10 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14) ≤ 22 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 9 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14) : ℝ) : ℂ) = evalL [8, 2, 2, -1, -2, 0, 2, 1, -2, -2] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^130 + w^124 + w^123 + w^121 - w^120 + w^119 + w^118 + w^117 + w^116 - w^114 - w^113 - w^111 + w^110 - w^109 - w^108 - w^107 - w^106 + w^104 + w^103 + w^101 - w^100 + w^99 + w^98 + w^97 + w^96 - w^94 - w^93 - w^91 + w^90 - w^89 - w^88 - w^87 - w^86 + w^84 + w^83 + w^81 - w^80 + w^79 + w^78 + w^77 + 2*w^76 - w^74 - w^73 - w^71 + 2*w^70 - w^68 - w^67 - 2*w^66 + w^65 + 2*w^64 + 2*w^63 + w^62 - 3*w^60 + w^57 + w^56 - 2*w^55 - 3*w^54 - 3*w^53 - w^52 + 3*w^50 - w^49 - w^47 - w^46 + 2*w^45 + 3*w^44 + 2*w^43 - 4*w^40 + w^39 - w^38 - 3*w^35 - 3*w^34 - 2*w^33 - w^31 + 4*w^30 - w^29 + w^28 + 2*w^25 + 2*w^24 + 2*w^23 + w^21 - 5*w^20 - 2*w^18 - w^17 + w^16 - w^15 - 2*w^14 - 2*w^13 + 6*w^10 + w^9 + 3*w^8 - 2*w^6 + w^5 + 2*w^4 + 2*w^3 - w^2 - w - 7) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_25_11 (w : ℂ) (h : w ^ 10 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14 + w ^ 16) ≤ 21 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 9 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14 + w ^ 16) : ℝ) : ℂ) = evalL [9, 0, 2, -2, -2, 0, 2, 2, -2] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^150 + w^148 + w^142 + w^141 - w^140 + w^139 - w^138 + w^137 + w^136 + w^135 + w^134 - w^131 + 2*w^130 - w^129 + w^128 - w^127 - w^126 - w^125 + w^123 + 2*w^121 - 2*w^120 + 2*w^119 + 2*w^117 + 2*w^116 + w^115 - w^113 - 2*w^111 + 2*w^110 - 2*w^109 - 2*w^107 - 2*w^106 - w^105 + w^103 + 2*w^101 - 2*w^100 + 2*w^99 + 2*w^97 + 2*w^96 + w^95 - w^93 - 2*w^91 + 2*w^90 - 2*w^89 - 2*w^87 - 2*w^86 - w^85 + w^83 + 2*w^81 - 2*w^80 + 2*w^79 + w^78 + 2*w^77 + 3*w^76 + w^75 - w^73 - 2*w^71 + 3*w^70 - 2*w^69 - w^68 - 2*w^67 - 3*w^66 + w^64 + 2*w^63 + w^62 + w^61 - 4*w^60 + 2*w^59 + 2*w^57 + 2*w^56 - w^55 - 2*w^54 - 3*w^53 - w^52 - 2*w^51 + 4*w^50 - 3*w^49 - 2*w^47 - 2*w^46 + w^45 + 2*w^44 + 2*w^43 + 2*w^41 - 5*w^40 + 3*w^39 - w^38 + w^37 + w^36 - 2*w^35 - 2*w^34 - 3*w^33 - 3*w^31 + 5*w^30 - 3*w^29 + w^28 - w^27 - w^26 + w^25 + 2*w^24 + 3*w^23 + 3*w^21 - 6*w^20 + 2*w^19 - 2*w^18 + 2*w^16 - w^15 - 2*w^14 - 3*w^13 - 2*w^11 + 7*w^10 - w^9 + 3*w^8 - w^7 - 2*w^6 + w^5 + 2*w^4 + 3*w^3 - w^2 + w - 8) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma cert_25_12 (w : ℂ) (h : w ^ 10 = -1) :
    Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14 + w ^ 16 + w ^ 9) ≤ 26 := by
  have hw : ‖w‖ = 1 := norm_one_of_pow (by norm_num) h
  have hc : (starRingEnd ℂ) w = -w ^ 9 := by
    rw [conj_eq_inv hw]; apply inv_eq_of_mul_eq_one_right; linear_combination -h
  have key : ((Complex.normSq ((1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14 + w ^ 16 + w ^ 9) : ℝ) : ℂ) = evalL [10, 0, 2, -4, -2, 0, 2, 4, -2] w := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_pow, map_one, hc, evalL]
    push_cast
    linear_combination (w^150 + w^148 + w^143 + w^142 + w^141 - w^140 + w^139 - w^138 + w^137 + w^136 + w^135 + w^134 - w^133 - w^131 + 2*w^130 - w^129 + w^128 - w^127 - w^126 + 2*w^123 + 2*w^121 - 2*w^120 + 2*w^119 + 2*w^117 + 2*w^116 - 2*w^113 - 2*w^111 + 2*w^110 - 2*w^109 - 2*w^107 - 2*w^106 + 2*w^103 + 2*w^101 - 2*w^100 + 2*w^99 + 2*w^97 + 2*w^96 - 2*w^93 - 2*w^91 + 2*w^90 - 2*w^89 - 3*w^87 - 2*w^86 - w^85 + 2*w^83 + 2*w^81 - 3*w^80 + w^79 + 3*w^77 + 2*w^76 + w^75 - w^74 - 3*w^73 - w^72 - 2*w^71 + 4*w^70 - w^69 - 3*w^67 - 2*w^66 + 2*w^64 + 4*w^63 + w^62 + w^61 - 5*w^60 + w^59 - w^58 + 3*w^57 + w^56 - w^55 - 3*w^54 - 5*w^53 - w^52 - 2*w^51 + 5*w^50 - 2*w^49 + w^48 - 3*w^47 - w^46 + w^45 + 2*w^44 + 4*w^43 + 2*w^41 - 6*w^40 + 2*w^39 - 2*w^38 + 2*w^37 - 2*w^35 - 2*w^34 - 5*w^33 - 3*w^31 + 6*w^30 - 2*w^29 + 2*w^28 - 2*w^27 - w^26 + w^25 + 2*w^24 + 5*w^23 + 3*w^21 - 7*w^20 + w^19 - 3*w^18 + 2*w^17 + 2*w^16 - w^15 - 2*w^14 - 5*w^13 - 2*w^11 + 8*w^10 + 3*w^8 - 3*w^7 - 2*w^6 + w^5 + 2*w^4 + 5*w^3 - w^2 + w - 9) * h
  exact normSq_le_of_evalL hw key (by norm_num)

lemma case_9 (χ : DirichletCharacter ℂ 9) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 9) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 9)‖ ≤ 3 := by
  obtain ⟨w, hwdef⟩ : ∃ w, χ 2 = w := ⟨_, rfl⟩
  have hw : w ^ 3 = -1 := by rw [← hwdef, ← map_pow, show (2 : ZMod 9) ^ 3 = -1 by decide, hneg]
  have hn' : n ≤ 4 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 9)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 9)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 9)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 9)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 4).trans (by rw [show ((Finset.Icc 1 4).filter (fun m => m.Coprime 9)).card = 3 by decide]; norm_num)
lemma case_11 (χ : DirichletCharacter ℂ 11) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 11) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 11)‖ ≤ 3 := by
  obtain ⟨w, hwdef⟩ : ∃ w, χ 2 = w := ⟨_, rfl⟩
  have hw : w ^ 5 = -1 := by rw [← hwdef, ← map_pow, show (2 : ZMod 11) ^ 5 = -1 by decide, hneg]
  have hn' : n ≤ 5 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 11)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 11)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 11)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 11)).card = 3 by decide]; norm_num)
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 4, χ ((m : ℕ) : ZMod 11) = (1:ℂ) + w ^ 1 + w ^ 8 + w ^ 2 := by
      rw [show Finset.Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 11) = w ^ 8 by rw [show (3 : ZMod 11) = 2 ^ 8 by decide, map_pow, hwdef], show χ (4 : ZMod 11) = w ^ 2 by rw [show (4 : ZMod 11) = 2 ^ 2 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_11_4 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 5, χ ((m : ℕ) : ZMod 11) = (1:ℂ) + w ^ 1 + w ^ 8 + w ^ 2 + w ^ 4 := by
      rw [show Finset.Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 11) = w ^ 8 by rw [show (3 : ZMod 11) = 2 ^ 8 by decide, map_pow, hwdef], show χ (4 : ZMod 11) = w ^ 2 by rw [show (4 : ZMod 11) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 11) = w ^ 4 by rw [show (5 : ZMod 11) = 2 ^ 4 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_11_5 w hw).trans (by norm_num))
lemma case_12 (χ : DirichletCharacter ℂ 12) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 12) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 12)‖ ≤ 2 := by
  have hn' : n ≤ 5 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 12)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 12)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 12)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 12)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 4).trans (by rw [show ((Finset.Icc 1 4).filter (fun m => m.Coprime 12)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 5).trans (by rw [show ((Finset.Icc 1 5).filter (fun m => m.Coprime 12)).card = 2 by decide]; norm_num)
lemma case_13 (χ : DirichletCharacter ℂ 13) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 13) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 13)‖ ≤ 16/5 := by
  obtain ⟨w, hwdef⟩ : ∃ w, χ 2 = w := ⟨_, rfl⟩
  have hw : w ^ 6 = -1 := by rw [← hwdef, ← map_pow, show (2 : ZMod 13) ^ 6 = -1 by decide, hneg]
  have hn' : n ≤ 6 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 13)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 13)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 13)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 13)).card = 3 by decide]; norm_num)
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 4, χ ((m : ℕ) : ZMod 13) = (1:ℂ) + w ^ 1 + w ^ 4 + w ^ 2 := by
      rw [show Finset.Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 13) = w ^ 4 by rw [show (3 : ZMod 13) = 2 ^ 4 by decide, map_pow, hwdef], show χ (4 : ZMod 13) = w ^ 2 by rw [show (4 : ZMod 13) = 2 ^ 2 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_13_4 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 5, χ ((m : ℕ) : ZMod 13) = (1:ℂ) + w ^ 1 + w ^ 4 + w ^ 2 + w ^ 9 := by
      rw [show Finset.Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 13) = w ^ 4 by rw [show (3 : ZMod 13) = 2 ^ 4 by decide, map_pow, hwdef], show χ (4 : ZMod 13) = w ^ 2 by rw [show (4 : ZMod 13) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 13) = w ^ 9 by rw [show (5 : ZMod 13) = 2 ^ 9 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_13_5 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 6, χ ((m : ℕ) : ZMod 13) = (1:ℂ) + w ^ 1 + w ^ 4 + w ^ 2 + w ^ 9 + w ^ 5 := by
      rw [show Finset.Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 13) = w ^ 4 by rw [show (3 : ZMod 13) = 2 ^ 4 by decide, map_pow, hwdef], show χ (4 : ZMod 13) = w ^ 2 by rw [show (4 : ZMod 13) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 13) = w ^ 9 by rw [show (5 : ZMod 13) = 2 ^ 9 by decide, map_pow, hwdef], show χ (6 : ZMod 13) = w ^ 5 by rw [show (6 : ZMod 13) = 2 ^ 5 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_13_6 w hw).trans (by norm_num))
lemma case_15 (χ : DirichletCharacter ℂ 15) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 15) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 15)‖ ≤ 4 := by
  have hn' : n ≤ 7 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 15)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 15)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 15)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 15)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 4).trans (by rw [show ((Finset.Icc 1 4).filter (fun m => m.Coprime 15)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 5).trans (by rw [show ((Finset.Icc 1 5).filter (fun m => m.Coprime 15)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 6).trans (by rw [show ((Finset.Icc 1 6).filter (fun m => m.Coprime 15)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 7).trans (by rw [show ((Finset.Icc 1 7).filter (fun m => m.Coprime 15)).card = 4 by decide]; norm_num)
lemma case_16 (χ : DirichletCharacter ℂ 16) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 16) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 16)‖ ≤ 4 := by
  have hn' : n ≤ 7 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 16)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 16)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 16)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 16)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 4).trans (by rw [show ((Finset.Icc 1 4).filter (fun m => m.Coprime 16)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 5).trans (by rw [show ((Finset.Icc 1 5).filter (fun m => m.Coprime 16)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 6).trans (by rw [show ((Finset.Icc 1 6).filter (fun m => m.Coprime 16)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 7).trans (by rw [show ((Finset.Icc 1 7).filter (fun m => m.Coprime 16)).card = 4 by decide]; norm_num)
lemma case_17 (χ : DirichletCharacter ℂ 17) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 17) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 17)‖ ≤ 4 := by
  obtain ⟨w, hwdef⟩ : ∃ w, χ 3 = w := ⟨_, rfl⟩
  have hw : w ^ 8 = -1 := by rw [← hwdef, ← map_pow, show (3 : ZMod 17) ^ 8 = -1 by decide, hneg]
  have hn' : n ≤ 8 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 17)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 17)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 17)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 17)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 4).trans (by rw [show ((Finset.Icc 1 4).filter (fun m => m.Coprime 17)).card = 4 by decide]; norm_num)
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 5, χ ((m : ℕ) : ZMod 17) = (1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5 := by
      rw [show Finset.Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, show χ (2 : ZMod 17) = w ^ 14 by rw [show (2 : ZMod 17) = 3 ^ 14 by decide, map_pow, hwdef], hwdef, show χ (4 : ZMod 17) = w ^ 12 by rw [show (4 : ZMod 17) = 3 ^ 12 by decide, map_pow, hwdef], show χ (5 : ZMod 17) = w ^ 5 by rw [show (5 : ZMod 17) = 3 ^ 5 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_17_5 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 6, χ ((m : ℕ) : ZMod 17) = (1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5 + w ^ 15 := by
      rw [show Finset.Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, show χ (2 : ZMod 17) = w ^ 14 by rw [show (2 : ZMod 17) = 3 ^ 14 by decide, map_pow, hwdef], hwdef, show χ (4 : ZMod 17) = w ^ 12 by rw [show (4 : ZMod 17) = 3 ^ 12 by decide, map_pow, hwdef], show χ (5 : ZMod 17) = w ^ 5 by rw [show (5 : ZMod 17) = 3 ^ 5 by decide, map_pow, hwdef], show χ (6 : ZMod 17) = w ^ 15 by rw [show (6 : ZMod 17) = 3 ^ 15 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_17_6 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 7, χ ((m : ℕ) : ZMod 17) = (1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5 + w ^ 15 + w ^ 11 := by
      rw [show Finset.Icc 1 7 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, show χ (2 : ZMod 17) = w ^ 14 by rw [show (2 : ZMod 17) = 3 ^ 14 by decide, map_pow, hwdef], hwdef, show χ (4 : ZMod 17) = w ^ 12 by rw [show (4 : ZMod 17) = 3 ^ 12 by decide, map_pow, hwdef], show χ (5 : ZMod 17) = w ^ 5 by rw [show (5 : ZMod 17) = 3 ^ 5 by decide, map_pow, hwdef], show χ (6 : ZMod 17) = w ^ 15 by rw [show (6 : ZMod 17) = 3 ^ 15 by decide, map_pow, hwdef], show χ (7 : ZMod 17) = w ^ 11 by rw [show (7 : ZMod 17) = 3 ^ 11 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_17_7 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 8, χ ((m : ℕ) : ZMod 17) = (1:ℂ) + w ^ 14 + w ^ 1 + w ^ 12 + w ^ 5 + w ^ 15 + w ^ 11 + w ^ 10 := by
      rw [show Finset.Icc 1 8 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, show χ (2 : ZMod 17) = w ^ 14 by rw [show (2 : ZMod 17) = 3 ^ 14 by decide, map_pow, hwdef], hwdef, show χ (4 : ZMod 17) = w ^ 12 by rw [show (4 : ZMod 17) = 3 ^ 12 by decide, map_pow, hwdef], show χ (5 : ZMod 17) = w ^ 5 by rw [show (5 : ZMod 17) = 3 ^ 5 by decide, map_pow, hwdef], show χ (6 : ZMod 17) = w ^ 15 by rw [show (6 : ZMod 17) = 3 ^ 15 by decide, map_pow, hwdef], show χ (7 : ZMod 17) = w ^ 11 by rw [show (7 : ZMod 17) = 3 ^ 11 by decide, map_pow, hwdef], show χ (8 : ZMod 17) = w ^ 10 by rw [show (8 : ZMod 17) = 3 ^ 10 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_17_8 w hw).trans (by norm_num))
lemma case_19 (χ : DirichletCharacter ℂ 19) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 19) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 19)‖ ≤ 23/5 := by
  obtain ⟨w, hwdef⟩ : ∃ w, χ 2 = w := ⟨_, rfl⟩
  have hw : w ^ 9 = -1 := by rw [← hwdef, ← map_pow, show (2 : ZMod 19) ^ 9 = -1 by decide, hneg]
  have hn' : n ≤ 9 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 19)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 19)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 19)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 19)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 4).trans (by rw [show ((Finset.Icc 1 4).filter (fun m => m.Coprime 19)).card = 4 by decide]; norm_num)
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 5, χ ((m : ℕ) : ZMod 19) = (1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 := by
      rw [show Finset.Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 19) = w ^ 13 by rw [show (3 : ZMod 19) = 2 ^ 13 by decide, map_pow, hwdef], show χ (4 : ZMod 19) = w ^ 2 by rw [show (4 : ZMod 19) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 19) = w ^ 16 by rw [show (5 : ZMod 19) = 2 ^ 16 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_19_5 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 6, χ ((m : ℕ) : ZMod 19) = (1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14 := by
      rw [show Finset.Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 19) = w ^ 13 by rw [show (3 : ZMod 19) = 2 ^ 13 by decide, map_pow, hwdef], show χ (4 : ZMod 19) = w ^ 2 by rw [show (4 : ZMod 19) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 19) = w ^ 16 by rw [show (5 : ZMod 19) = 2 ^ 16 by decide, map_pow, hwdef], show χ (6 : ZMod 19) = w ^ 14 by rw [show (6 : ZMod 19) = 2 ^ 14 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_19_6 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 7, χ ((m : ℕ) : ZMod 19) = (1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14 + w ^ 6 := by
      rw [show Finset.Icc 1 7 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 19) = w ^ 13 by rw [show (3 : ZMod 19) = 2 ^ 13 by decide, map_pow, hwdef], show χ (4 : ZMod 19) = w ^ 2 by rw [show (4 : ZMod 19) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 19) = w ^ 16 by rw [show (5 : ZMod 19) = 2 ^ 16 by decide, map_pow, hwdef], show χ (6 : ZMod 19) = w ^ 14 by rw [show (6 : ZMod 19) = 2 ^ 14 by decide, map_pow, hwdef], show χ (7 : ZMod 19) = w ^ 6 by rw [show (7 : ZMod 19) = 2 ^ 6 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_19_7 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 8, χ ((m : ℕ) : ZMod 19) = (1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14 + w ^ 6 + w ^ 3 := by
      rw [show Finset.Icc 1 8 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 19) = w ^ 13 by rw [show (3 : ZMod 19) = 2 ^ 13 by decide, map_pow, hwdef], show χ (4 : ZMod 19) = w ^ 2 by rw [show (4 : ZMod 19) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 19) = w ^ 16 by rw [show (5 : ZMod 19) = 2 ^ 16 by decide, map_pow, hwdef], show χ (6 : ZMod 19) = w ^ 14 by rw [show (6 : ZMod 19) = 2 ^ 14 by decide, map_pow, hwdef], show χ (7 : ZMod 19) = w ^ 6 by rw [show (7 : ZMod 19) = 2 ^ 6 by decide, map_pow, hwdef], show χ (8 : ZMod 19) = w ^ 3 by rw [show (8 : ZMod 19) = 2 ^ 3 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_19_8 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 9, χ ((m : ℕ) : ZMod 19) = (1:ℂ) + w ^ 1 + w ^ 13 + w ^ 2 + w ^ 16 + w ^ 14 + w ^ 6 + w ^ 3 + w ^ 8 := by
      rw [show Finset.Icc 1 9 = ({1,2,3,4,5,6,7,8,9} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 19) = w ^ 13 by rw [show (3 : ZMod 19) = 2 ^ 13 by decide, map_pow, hwdef], show χ (4 : ZMod 19) = w ^ 2 by rw [show (4 : ZMod 19) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 19) = w ^ 16 by rw [show (5 : ZMod 19) = 2 ^ 16 by decide, map_pow, hwdef], show χ (6 : ZMod 19) = w ^ 14 by rw [show (6 : ZMod 19) = 2 ^ 14 by decide, map_pow, hwdef], show χ (7 : ZMod 19) = w ^ 6 by rw [show (7 : ZMod 19) = 2 ^ 6 by decide, map_pow, hwdef], show χ (8 : ZMod 19) = w ^ 3 by rw [show (8 : ZMod 19) = 2 ^ 3 by decide, map_pow, hwdef], show χ (9 : ZMod 19) = w ^ 8 by rw [show (9 : ZMod 19) = 2 ^ 8 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_19_9 w hw).trans (by norm_num))
lemma case_20 (χ : DirichletCharacter ℂ 20) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 20) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 20)‖ ≤ 4 := by
  have hn' : n ≤ 9 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 20)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 20)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 20)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 20)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 4).trans (by rw [show ((Finset.Icc 1 4).filter (fun m => m.Coprime 20)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 5).trans (by rw [show ((Finset.Icc 1 5).filter (fun m => m.Coprime 20)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 6).trans (by rw [show ((Finset.Icc 1 6).filter (fun m => m.Coprime 20)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 7).trans (by rw [show ((Finset.Icc 1 7).filter (fun m => m.Coprime 20)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 8).trans (by rw [show ((Finset.Icc 1 8).filter (fun m => m.Coprime 20)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 9).trans (by rw [show ((Finset.Icc 1 9).filter (fun m => m.Coprime 20)).card = 4 by decide]; norm_num)
lemma case_21 (χ : DirichletCharacter ℂ 21) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 21) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 21)‖ ≤ 6 := by
  have hn' : n ≤ 10 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 21)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 21)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 21)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 21)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 4).trans (by rw [show ((Finset.Icc 1 4).filter (fun m => m.Coprime 21)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 5).trans (by rw [show ((Finset.Icc 1 5).filter (fun m => m.Coprime 21)).card = 4 by decide]; norm_num)
  · exact (triv_bound χ 6).trans (by rw [show ((Finset.Icc 1 6).filter (fun m => m.Coprime 21)).card = 4 by decide]; norm_num)
  · exact (triv_bound χ 7).trans (by rw [show ((Finset.Icc 1 7).filter (fun m => m.Coprime 21)).card = 4 by decide]; norm_num)
  · exact (triv_bound χ 8).trans (by rw [show ((Finset.Icc 1 8).filter (fun m => m.Coprime 21)).card = 5 by decide]; norm_num)
  · exact (triv_bound χ 9).trans (by rw [show ((Finset.Icc 1 9).filter (fun m => m.Coprime 21)).card = 5 by decide]; norm_num)
  · exact (triv_bound χ 10).trans (by rw [show ((Finset.Icc 1 10).filter (fun m => m.Coprime 21)).card = 6 by decide]; norm_num)
lemma case_23 (χ : DirichletCharacter ℂ 23) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 23) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 23)‖ ≤ 5 := by
  obtain ⟨w, hwdef⟩ : ∃ w, χ 5 = w := ⟨_, rfl⟩
  have hw : w ^ 11 = -1 := by rw [← hwdef, ← map_pow, show (5 : ZMod 23) ^ 11 = -1 by decide, hneg]
  have hn' : n ≤ 11 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 23)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 23)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 23)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 23)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 4).trans (by rw [show ((Finset.Icc 1 4).filter (fun m => m.Coprime 23)).card = 4 by decide]; norm_num)
  · exact (triv_bound χ 5).trans (by rw [show ((Finset.Icc 1 5).filter (fun m => m.Coprime 23)).card = 5 by decide]; norm_num)
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 6, χ ((m : ℕ) : ZMod 23) = (1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 := by
      rw [show Finset.Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, show χ (2 : ZMod 23) = w ^ 2 by rw [show (2 : ZMod 23) = 5 ^ 2 by decide, map_pow, hwdef], show χ (3 : ZMod 23) = w ^ 16 by rw [show (3 : ZMod 23) = 5 ^ 16 by decide, map_pow, hwdef], show χ (4 : ZMod 23) = w ^ 4 by rw [show (4 : ZMod 23) = 5 ^ 4 by decide, map_pow, hwdef], hwdef, show χ (6 : ZMod 23) = w ^ 18 by rw [show (6 : ZMod 23) = 5 ^ 18 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_23_6 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 7, χ ((m : ℕ) : ZMod 23) = (1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 := by
      rw [show Finset.Icc 1 7 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, show χ (2 : ZMod 23) = w ^ 2 by rw [show (2 : ZMod 23) = 5 ^ 2 by decide, map_pow, hwdef], show χ (3 : ZMod 23) = w ^ 16 by rw [show (3 : ZMod 23) = 5 ^ 16 by decide, map_pow, hwdef], show χ (4 : ZMod 23) = w ^ 4 by rw [show (4 : ZMod 23) = 5 ^ 4 by decide, map_pow, hwdef], hwdef, show χ (6 : ZMod 23) = w ^ 18 by rw [show (6 : ZMod 23) = 5 ^ 18 by decide, map_pow, hwdef], show χ (7 : ZMod 23) = w ^ 19 by rw [show (7 : ZMod 23) = 5 ^ 19 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_23_7 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 8, χ ((m : ℕ) : ZMod 23) = (1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6 := by
      rw [show Finset.Icc 1 8 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, show χ (2 : ZMod 23) = w ^ 2 by rw [show (2 : ZMod 23) = 5 ^ 2 by decide, map_pow, hwdef], show χ (3 : ZMod 23) = w ^ 16 by rw [show (3 : ZMod 23) = 5 ^ 16 by decide, map_pow, hwdef], show χ (4 : ZMod 23) = w ^ 4 by rw [show (4 : ZMod 23) = 5 ^ 4 by decide, map_pow, hwdef], hwdef, show χ (6 : ZMod 23) = w ^ 18 by rw [show (6 : ZMod 23) = 5 ^ 18 by decide, map_pow, hwdef], show χ (7 : ZMod 23) = w ^ 19 by rw [show (7 : ZMod 23) = 5 ^ 19 by decide, map_pow, hwdef], show χ (8 : ZMod 23) = w ^ 6 by rw [show (8 : ZMod 23) = 5 ^ 6 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_23_8 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 9, χ ((m : ℕ) : ZMod 23) = (1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6 + w ^ 10 := by
      rw [show Finset.Icc 1 9 = ({1,2,3,4,5,6,7,8,9} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, show χ (2 : ZMod 23) = w ^ 2 by rw [show (2 : ZMod 23) = 5 ^ 2 by decide, map_pow, hwdef], show χ (3 : ZMod 23) = w ^ 16 by rw [show (3 : ZMod 23) = 5 ^ 16 by decide, map_pow, hwdef], show χ (4 : ZMod 23) = w ^ 4 by rw [show (4 : ZMod 23) = 5 ^ 4 by decide, map_pow, hwdef], hwdef, show χ (6 : ZMod 23) = w ^ 18 by rw [show (6 : ZMod 23) = 5 ^ 18 by decide, map_pow, hwdef], show χ (7 : ZMod 23) = w ^ 19 by rw [show (7 : ZMod 23) = 5 ^ 19 by decide, map_pow, hwdef], show χ (8 : ZMod 23) = w ^ 6 by rw [show (8 : ZMod 23) = 5 ^ 6 by decide, map_pow, hwdef], show χ (9 : ZMod 23) = w ^ 10 by rw [show (9 : ZMod 23) = 5 ^ 10 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_23_9 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 10, χ ((m : ℕ) : ZMod 23) = (1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6 + w ^ 10 + w ^ 3 := by
      rw [show Finset.Icc 1 10 = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, show χ (2 : ZMod 23) = w ^ 2 by rw [show (2 : ZMod 23) = 5 ^ 2 by decide, map_pow, hwdef], show χ (3 : ZMod 23) = w ^ 16 by rw [show (3 : ZMod 23) = 5 ^ 16 by decide, map_pow, hwdef], show χ (4 : ZMod 23) = w ^ 4 by rw [show (4 : ZMod 23) = 5 ^ 4 by decide, map_pow, hwdef], hwdef, show χ (6 : ZMod 23) = w ^ 18 by rw [show (6 : ZMod 23) = 5 ^ 18 by decide, map_pow, hwdef], show χ (7 : ZMod 23) = w ^ 19 by rw [show (7 : ZMod 23) = 5 ^ 19 by decide, map_pow, hwdef], show χ (8 : ZMod 23) = w ^ 6 by rw [show (8 : ZMod 23) = 5 ^ 6 by decide, map_pow, hwdef], show χ (9 : ZMod 23) = w ^ 10 by rw [show (9 : ZMod 23) = 5 ^ 10 by decide, map_pow, hwdef], show χ (10 : ZMod 23) = w ^ 3 by rw [show (10 : ZMod 23) = 5 ^ 3 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_23_10 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 11, χ ((m : ℕ) : ZMod 23) = (1:ℂ) + w ^ 2 + w ^ 16 + w ^ 4 + w ^ 1 + w ^ 18 + w ^ 19 + w ^ 6 + w ^ 10 + w ^ 3 + w ^ 9 := by
      rw [show Finset.Icc 1 11 = ({1,2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, show χ (2 : ZMod 23) = w ^ 2 by rw [show (2 : ZMod 23) = 5 ^ 2 by decide, map_pow, hwdef], show χ (3 : ZMod 23) = w ^ 16 by rw [show (3 : ZMod 23) = 5 ^ 16 by decide, map_pow, hwdef], show χ (4 : ZMod 23) = w ^ 4 by rw [show (4 : ZMod 23) = 5 ^ 4 by decide, map_pow, hwdef], hwdef, show χ (6 : ZMod 23) = w ^ 18 by rw [show (6 : ZMod 23) = 5 ^ 18 by decide, map_pow, hwdef], show χ (7 : ZMod 23) = w ^ 19 by rw [show (7 : ZMod 23) = 5 ^ 19 by decide, map_pow, hwdef], show χ (8 : ZMod 23) = w ^ 6 by rw [show (8 : ZMod 23) = 5 ^ 6 by decide, map_pow, hwdef], show χ (9 : ZMod 23) = w ^ 10 by rw [show (9 : ZMod 23) = 5 ^ 10 by decide, map_pow, hwdef], show χ (10 : ZMod 23) = w ^ 3 by rw [show (10 : ZMod 23) = 5 ^ 3 by decide, map_pow, hwdef], show χ (11 : ZMod 23) = w ^ 9 by rw [show (11 : ZMod 23) = 5 ^ 9 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_23_11 w hw).trans (by norm_num))
lemma case_24 (χ : DirichletCharacter ℂ 24) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 24) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 24)‖ ≤ 4 := by
  have hn' : n ≤ 11 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 24)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 24)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 24)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 24)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 4).trans (by rw [show ((Finset.Icc 1 4).filter (fun m => m.Coprime 24)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 5).trans (by rw [show ((Finset.Icc 1 5).filter (fun m => m.Coprime 24)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 6).trans (by rw [show ((Finset.Icc 1 6).filter (fun m => m.Coprime 24)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 7).trans (by rw [show ((Finset.Icc 1 7).filter (fun m => m.Coprime 24)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 8).trans (by rw [show ((Finset.Icc 1 8).filter (fun m => m.Coprime 24)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 9).trans (by rw [show ((Finset.Icc 1 9).filter (fun m => m.Coprime 24)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 10).trans (by rw [show ((Finset.Icc 1 10).filter (fun m => m.Coprime 24)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 11).trans (by rw [show ((Finset.Icc 1 11).filter (fun m => m.Coprime 24)).card = 4 by decide]; norm_num)
lemma case_25 (χ : DirichletCharacter ℂ 25) (hneg : χ (-1) = -1) (n : ℕ) (hn : 2 * n < 25) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 25)‖ ≤ 51/10 := by
  obtain ⟨w, hwdef⟩ : ∃ w, χ 2 = w := ⟨_, rfl⟩
  have hw : w ^ 10 = -1 := by rw [← hwdef, ← map_pow, show (2 : ZMod 25) ^ 10 = -1 by decide, hneg]
  have hn' : n ≤ 12 := by omega
  interval_cases n
  · exact (triv_bound χ 0).trans (by rw [show ((Finset.Icc 1 0).filter (fun m => m.Coprime 25)).card = 0 by decide]; norm_num)
  · exact (triv_bound χ 1).trans (by rw [show ((Finset.Icc 1 1).filter (fun m => m.Coprime 25)).card = 1 by decide]; norm_num)
  · exact (triv_bound χ 2).trans (by rw [show ((Finset.Icc 1 2).filter (fun m => m.Coprime 25)).card = 2 by decide]; norm_num)
  · exact (triv_bound χ 3).trans (by rw [show ((Finset.Icc 1 3).filter (fun m => m.Coprime 25)).card = 3 by decide]; norm_num)
  · exact (triv_bound χ 4).trans (by rw [show ((Finset.Icc 1 4).filter (fun m => m.Coprime 25)).card = 4 by decide]; norm_num)
  · exact (triv_bound χ 5).trans (by rw [show ((Finset.Icc 1 5).filter (fun m => m.Coprime 25)).card = 4 by decide]; norm_num)
  · exact (triv_bound χ 6).trans (by rw [show ((Finset.Icc 1 6).filter (fun m => m.Coprime 25)).card = 5 by decide]; norm_num)
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 7, χ ((m : ℕ) : ZMod 25) = (1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 := by
      rw [show Finset.Icc 1 7 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 25) = w ^ 7 by rw [show (3 : ZMod 25) = 2 ^ 7 by decide, map_pow, hwdef], show χ (4 : ZMod 25) = w ^ 2 by rw [show (4 : ZMod 25) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 25) = 0 by simpa using chi_nonunit χ 5 (by norm_num), show χ (6 : ZMod 25) = w ^ 8 by rw [show (6 : ZMod 25) = 2 ^ 8 by decide, map_pow, hwdef], show χ (7 : ZMod 25) = w ^ 5 by rw [show (7 : ZMod 25) = 2 ^ 5 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_25_7 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 8, χ ((m : ℕ) : ZMod 25) = (1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 := by
      rw [show Finset.Icc 1 8 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 25) = w ^ 7 by rw [show (3 : ZMod 25) = 2 ^ 7 by decide, map_pow, hwdef], show χ (4 : ZMod 25) = w ^ 2 by rw [show (4 : ZMod 25) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 25) = 0 by simpa using chi_nonunit χ 5 (by norm_num), show χ (6 : ZMod 25) = w ^ 8 by rw [show (6 : ZMod 25) = 2 ^ 8 by decide, map_pow, hwdef], show χ (7 : ZMod 25) = w ^ 5 by rw [show (7 : ZMod 25) = 2 ^ 5 by decide, map_pow, hwdef], show χ (8 : ZMod 25) = w ^ 3 by rw [show (8 : ZMod 25) = 2 ^ 3 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_25_8 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 9, χ ((m : ℕ) : ZMod 25) = (1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14 := by
      rw [show Finset.Icc 1 9 = ({1,2,3,4,5,6,7,8,9} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 25) = w ^ 7 by rw [show (3 : ZMod 25) = 2 ^ 7 by decide, map_pow, hwdef], show χ (4 : ZMod 25) = w ^ 2 by rw [show (4 : ZMod 25) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 25) = 0 by simpa using chi_nonunit χ 5 (by norm_num), show χ (6 : ZMod 25) = w ^ 8 by rw [show (6 : ZMod 25) = 2 ^ 8 by decide, map_pow, hwdef], show χ (7 : ZMod 25) = w ^ 5 by rw [show (7 : ZMod 25) = 2 ^ 5 by decide, map_pow, hwdef], show χ (8 : ZMod 25) = w ^ 3 by rw [show (8 : ZMod 25) = 2 ^ 3 by decide, map_pow, hwdef], show χ (9 : ZMod 25) = w ^ 14 by rw [show (9 : ZMod 25) = 2 ^ 14 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_25_9 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 10, χ ((m : ℕ) : ZMod 25) = (1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14 := by
      rw [show Finset.Icc 1 10 = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 25) = w ^ 7 by rw [show (3 : ZMod 25) = 2 ^ 7 by decide, map_pow, hwdef], show χ (4 : ZMod 25) = w ^ 2 by rw [show (4 : ZMod 25) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 25) = 0 by simpa using chi_nonunit χ 5 (by norm_num), show χ (6 : ZMod 25) = w ^ 8 by rw [show (6 : ZMod 25) = 2 ^ 8 by decide, map_pow, hwdef], show χ (7 : ZMod 25) = w ^ 5 by rw [show (7 : ZMod 25) = 2 ^ 5 by decide, map_pow, hwdef], show χ (8 : ZMod 25) = w ^ 3 by rw [show (8 : ZMod 25) = 2 ^ 3 by decide, map_pow, hwdef], show χ (9 : ZMod 25) = w ^ 14 by rw [show (9 : ZMod 25) = 2 ^ 14 by decide, map_pow, hwdef], show χ (10 : ZMod 25) = 0 by simpa using chi_nonunit χ 10 (by norm_num)]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_25_10 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 11, χ ((m : ℕ) : ZMod 25) = (1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14 + w ^ 16 := by
      rw [show Finset.Icc 1 11 = ({1,2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 25) = w ^ 7 by rw [show (3 : ZMod 25) = 2 ^ 7 by decide, map_pow, hwdef], show χ (4 : ZMod 25) = w ^ 2 by rw [show (4 : ZMod 25) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 25) = 0 by simpa using chi_nonunit χ 5 (by norm_num), show χ (6 : ZMod 25) = w ^ 8 by rw [show (6 : ZMod 25) = 2 ^ 8 by decide, map_pow, hwdef], show χ (7 : ZMod 25) = w ^ 5 by rw [show (7 : ZMod 25) = 2 ^ 5 by decide, map_pow, hwdef], show χ (8 : ZMod 25) = w ^ 3 by rw [show (8 : ZMod 25) = 2 ^ 3 by decide, map_pow, hwdef], show χ (9 : ZMod 25) = w ^ 14 by rw [show (9 : ZMod 25) = 2 ^ 14 by decide, map_pow, hwdef], show χ (10 : ZMod 25) = 0 by simpa using chi_nonunit χ 10 (by norm_num), show χ (11 : ZMod 25) = w ^ 16 by rw [show (11 : ZMod 25) = 2 ^ 16 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_25_11 w hw).trans (by norm_num))
  · have hS : ∑ m ∈ Finset.Icc (1 : ℕ) 12, χ ((m : ℕ) : ZMod 25) = (1:ℂ) + w ^ 1 + w ^ 7 + w ^ 2 + w ^ 8 + w ^ 5 + w ^ 3 + w ^ 14 + w ^ 16 + w ^ 9 := by
      rw [show Finset.Icc 1 12 = ({1,2,3,4,5,6,7,8,9,10,11,12} : Finset ℕ) by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      rw [map_one χ, hwdef, show χ (3 : ZMod 25) = w ^ 7 by rw [show (3 : ZMod 25) = 2 ^ 7 by decide, map_pow, hwdef], show χ (4 : ZMod 25) = w ^ 2 by rw [show (4 : ZMod 25) = 2 ^ 2 by decide, map_pow, hwdef], show χ (5 : ZMod 25) = 0 by simpa using chi_nonunit χ 5 (by norm_num), show χ (6 : ZMod 25) = w ^ 8 by rw [show (6 : ZMod 25) = 2 ^ 8 by decide, map_pow, hwdef], show χ (7 : ZMod 25) = w ^ 5 by rw [show (7 : ZMod 25) = 2 ^ 5 by decide, map_pow, hwdef], show χ (8 : ZMod 25) = w ^ 3 by rw [show (8 : ZMod 25) = 2 ^ 3 by decide, map_pow, hwdef], show χ (9 : ZMod 25) = w ^ 14 by rw [show (9 : ZMod 25) = 2 ^ 14 by decide, map_pow, hwdef], show χ (10 : ZMod 25) = 0 by simpa using chi_nonunit χ 10 (by norm_num), show χ (11 : ZMod 25) = w ^ 16 by rw [show (11 : ZMod 25) = 2 ^ 16 by decide, map_pow, hwdef], show χ (12 : ZMod 25) = w ^ 9 by rw [show (12 : ZMod 25) = 2 ^ 9 by decide, map_pow, hwdef]]
      ring
    rw [hS]; exact norm_le_of_normSq (by norm_num) ((cert_25_12 w hw).trans (by norm_num))
end LL_DecompF6553_Aux

open LL_DecompF6553_Aux in
theorem solution {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq9 : 9 ≤ q) (hq25 : q ≤ 25) (hq4 : q % 4 ≠ 2)
    (n : ℕ) (hn : 2 * n < q)
    (hbig : sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) < n) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  have hneg := neg_one_val χ h_odd
  interval_cases q <;> (try omega)
  · obtain ⟨h1, h2⟩ := log_lo9 ((9 : ℕ) : ℝ) (by norm_num)
    exact (case_9 χ hneg n hn).trans (B_ge _ 3.0 _ 2 0.6931471803 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo9 ((11 : ℕ) : ℝ) (by norm_num)
    exact (case_11 χ hneg n hn).trans (B_ge _ 3.31 _ 2 0.6931471803 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo9 ((12 : ℕ) : ℝ) (by norm_num)
    exact (case_12 χ hneg n hn).trans (B_ge _ 3.46 _ 2 0.6931471803 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo9 ((13 : ℕ) : ℝ) (by norm_num)
    exact (case_13 χ hneg n hn).trans (B_ge _ 3.6 _ 2 0.6931471803 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo9 ((15 : ℕ) : ℝ) (by norm_num)
    exact (case_15 χ hneg n hn).trans (B_ge _ 3.87 _ 2 0.6931471803 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo9 ((16 : ℕ) : ℝ) (by norm_num)
    exact (case_16 χ hneg n hn).trans (B_ge _ 4.0 _ 2 0.6931471803 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo9 ((17 : ℕ) : ℝ) (by norm_num)
    exact (case_17 χ hneg n hn).trans (B_ge _ 4.12 _ 2 0.6931471803 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo9 ((19 : ℕ) : ℝ) (by norm_num)
    exact (case_19 χ hneg n hn).trans (B_ge _ 4.35 _ 2 0.6931471803 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo9 ((20 : ℕ) : ℝ) (by norm_num)
    exact (case_20 χ hneg n hn).trans (B_ge _ 4.47 _ 2 0.6931471803 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo21 ((21 : ℕ) : ℝ) (by norm_num)
    exact (case_21 χ hneg n hn).trans (B_ge _ 4.58 _ 3 1 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo21 ((23 : ℕ) : ℝ) (by norm_num)
    exact (case_23 χ hneg n hn).trans (B_ge _ 4.79 _ 3 1 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo21 ((24 : ℕ) : ℝ) (by norm_num)
    exact (case_24 χ hneg n hn).trans (B_ge _ 4.89 _ 3 1 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := log_lo21 ((25 : ℕ) : ℝ) (by norm_num)
    exact (case_25 χ hneg n hn).trans (B_ge _ 5.0 _ 3 1 (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
