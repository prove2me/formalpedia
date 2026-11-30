-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.parametric_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:58:50.893955+00:00
-- url     : https://prove2.me/submissions/808fca91-92c8-4fc7-9ce7-65f6577f1cbd

import Mathlib
import Definitions.hex_cf.hex_e8.Def_WangRenyiEntropy_Noninteger_SamplingExperiment
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WangRenyiEntropy.Noninteger
namespace PARAMaux
lemma law_nonneg {d : ℕ} (p : Law d) (i : Fin d) : 0 ≤ p.val i := p.2.1 i
lemma law_sum {d : ℕ} (p : Law d) : ∑ i, p.val i = 1 := p.2.2
lemma succ_eq {d n : ℕ} (A : Estimator (Word d n)) (p : Law d) (t ε : ℝ) :
    successProbability (multinomialLaw n p) A t ε =
      ENNReal.ofReal (∑ w : Word d n, (∏ j, p.val (w j)) *
        ((A w : Measure ℝ) {z | |z - t| ≤ ε}).toReal) := by
  unfold successProbability multinomialLaw
  rw [lintegral_finsetSum_measure]
  have hP : ∀ w : Word d n, 0 ≤ ∏ j, p.val (w j) := fun w =>
    Finset.prod_nonneg fun j _ => law_nonneg p (w j)
  rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (hP w) ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, ENNReal.ofReal_mul (hP w),
    ENNReal.ofReal_toReal (measure_ne_top _ _), smul_eq_mul]
lemma sum_prod_word {d n : ℕ} (g : Fin d → ℝ) :
    ∑ w : Word d n, ∏ j, g (w j) = (∑ i, g i) ^ n := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin d) => g i)]
  simp
lemma two_thirds : (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
lemma lecam {d n : ℕ} (A : Estimator (Word d n)) (p q : Law d) (hp : ∀ i, 0 < p.val i)
    (t₁ t₂ ε : ℝ) (hsep : 2 * ε < |t₁ - t₂|)
    (hchi : (∑ i, q.val i ^ 2 / p.val i) ^ n < 13 / 9) :
    successProbability (multinomialLaw n p) A t₁ ε < 2 / 3 ∨
    successProbability (multinomialLaw n q) A t₂ ε < 2 / 3 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [succ_eq, two_thirds] at h1 h2
  set P : Word d n → ℝ := fun w => ∏ j, p.val (w j) with hPdef
  set Q : Word d n → ℝ := fun w => ∏ j, q.val (w j) with hQdef
  set a : Word d n → ℝ := fun w => ((A w : Measure ℝ) {z | |z - t₁| ≤ ε}).toReal with hadef
  set b : Word d n → ℝ := fun w => ((A w : Measure ℝ) {z | |z - t₂| ≤ ε}).toReal with hbdef
  have hPpos : ∀ w, 0 < P w := fun w => Finset.prod_pos fun j _ => hp (w j)
  have hQnn : ∀ w, 0 ≤ Q w := fun w => Finset.prod_nonneg fun j _ => law_nonneg q (w j)
  have ha0 : ∀ w, 0 ≤ a w := fun w => ENNReal.toReal_nonneg
  have hb0 : ∀ w, 0 ≤ b w := fun w => ENNReal.toReal_nonneg
  have hsumP : ∑ w, P w = 1 := by simp only [P]; rw [sum_prod_word, law_sum]; simp
  have hsumQ : ∑ w, Q w = 1 := by simp only [Q]; rw [sum_prod_word, law_sum]; simp
  have hdisj : Disjoint {z : ℝ | |z - t₁| ≤ ε} {z | |z - t₂| ≤ ε} := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [Set.mem_ofPred_eq] at hz1 hz2
    have h3 := abs_sub_le t₁ z t₂
    rw [abs_sub_comm t₁ z] at h3
    linarith
  have hab : ∀ w, a w + b w ≤ 1 := by
    intro w
    have hm : MeasurableSet {z : ℝ | |z - t₂| ≤ ε} :=
      measurableSet_le (by fun_prop) measurable_const
    have hu := measure_union hdisj hm (μ := (A w : Measure ℝ))
    have hle : (A w : Measure ℝ) ({z | |z - t₁| ≤ ε} ∪ {z | |z - t₂| ≤ ε}) ≤ 1 := prob_le_one
    rw [hu] at hle
    simp only [a, b]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hA : 2 / 3 ≤ ∑ w, P w * a w :=
    (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun w _ =>
      mul_nonneg (hPpos w).le (ha0 w))).1 h1
  have hB : 2 / 3 ≤ ∑ w, Q w * b w :=
    (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun w _ =>
      mul_nonneg (hQnn w) (hb0 w))).1 h2
  have hQa : ∑ w, Q w * a w ≤ 1 / 3 := by
    have : ∑ w, Q w * a w + ∑ w, Q w * b w ≤ ∑ w, Q w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      nlinarith [hab w, hQnn w]
    linarith
  have hdiff : 1 / 3 ≤ ∑ w, (P w - Q w) * a w := by
    have : ∑ w, (P w - Q w) * a w = ∑ w, P w * a w - ∑ w, Q w * a w := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ => by ring
    linarith
  have hterm : ∀ w, (P w - Q w) * a w ≤ ((P w - Q w) + |P w - Q w|) / 2 := by
    intro w
    have ha1 : a w ≤ 1 := by linarith [hab w, hb0 w]
    rcases le_total 0 (P w - Q w) with h | h
    · rw [abs_of_nonneg h]; nlinarith [ha0 w]
    · rw [abs_of_nonpos h]; nlinarith [ha0 w]
  have hL1 : 2 / 3 ≤ ∑ w, |P w - Q w| := by
    have h4 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hterm w
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumP, hsumQ] at h4
    linarith
  have hCS := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun w => |P w - Q w|)
    (g := P) (fun w _ => hPpos w)
  rw [hsumP, div_one] at hCS
  have hchi2 : ∑ w, |P w - Q w| ^ 2 / P w = ∑ w, Q w ^ 2 / P w - 1 := by
    have : ∀ w, |P w - Q w| ^ 2 / P w = Q w ^ 2 / P w - 2 * Q w + P w := by
      intro w; rw [sq_abs]; field_simp [(hPpos w).ne']; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumP, hsumQ]; ring
  have hprod : ∑ w, Q w ^ 2 / P w = (∑ i, q.val i ^ 2 / p.val i) ^ n := by
    rw [← sum_prod_word]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [P, Q, Finset.prod_div_distrib, Finset.prod_pow]
  rw [hchi2, hprod] at hCS
  nlinarith
noncomputable def tvec (k : ℕ) (m : ℝ) : Fin (k + 1) → ℝ := fun i => if i = 0 then m else (1 - m) / k
lemma tvec_isLaw (k : ℕ) (hk : 1 ≤ k) (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    QAlgorithms.Papers.Independent.Information100.P56.IsLaw (tvec k m) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun i => ?_, ?_⟩
  · unfold tvec; split_ifs
    · exact h0
    · exact div_nonneg (by linarith) hk'.le
  · rw [Fin.sum_univ_succ]
    simp only [tvec, if_pos, Fin.succ_ne_zero, if_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
lemma tvec_pos (k : ℕ) (hk : 1 ≤ k) (m : ℝ) (h0 : 0 < m) (h1 : m < 1) (i : Fin (k + 1)) :
    0 < tvec k m i := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold tvec; split_ifs
  · exact h0
  · exact div_pos (by linarith) hk'
lemma Fsum_eq (k : ℕ) (hk : 1 ≤ k) (α m : ℝ) (hm : m ≤ 1) :
    ∑ i, tvec k m i ^ α = m ^ α + (k : ℝ) ^ (1 - α) * (1 - m) ^ α := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Fin.sum_univ_succ]
  simp only [tvec, Fin.succ_ne_zero, if_false]
  simp only [if_pos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.div_rpow (by linarith) hk'.le, Real.rpow_sub hk', Real.rpow_one]
  ring
lemma chi_eq (k : ℕ) (hk : 1 ≤ k) (m₀ m₁ : ℝ) (h0 : 0 < m₀) (h1 : m₀ < 1) :
    ∑ i, tvec k m₁ i ^ 2 / tvec k m₀ i = 1 + (m₁ - m₀) ^ 2 / (m₀ * (1 - m₀)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Fin.sum_univ_succ]
  simp only [tvec, Fin.succ_ne_zero, if_false, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (1 - m₀) ≠ 0 := by linarith
  field_simp
  ring
lemma entropy_eq {d : ℕ} (α : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) (p : Law d) :
    entropy α p = Real.log (∑ i, p.val i ^ α) / (1 - α) := by
  unfold entropy QAlgorithms.Papers.Independent.Advance50.P23.classicalRenyi
  rw [if_neg hα1]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Real.rpow_eq_pow]
  split_ifs with h
  · rw [h, Real.zero_rpow hα.ne']
  · rfl
lemma gap {α Fp Fq x ε : ℝ} (hα1 : α ≠ 1) (hFp : 0 < Fp) (hFq : (1 + x) * Fp ≤ Fq)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hε : 2 * |1 - α| * ε < x / 2) :
    2 * ε < |Real.log Fp / (1 - α) - Real.log Fq / (1 - α)| := by
  have hpos : 0 < |1 - α| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hα1))
  rw [← sub_div, abs_div, lt_div_iff₀ hpos]
  have hFq0 : 0 < Fq := by nlinarith
  have hlog : Real.log (1 + x) ≤ Real.log Fq - Real.log Fp := by
    rw [← Real.log_div hFq0.ne' hFp.ne']
    apply Real.log_le_log (by linarith)
    rw [le_div_iff₀ hFp]; linarith
  have hl2 : x / 2 ≤ Real.log (1 + x) := by
    have h3 := Real.one_sub_inv_le_log_of_pos (x := 1 + x) (by linarith)
    have h4 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    linarith
  rw [abs_sub_comm (Real.log Fp), abs_of_nonneg (a := Real.log Fq - Real.log Fp) (by linarith)]
  nlinarith
lemma conv_bound {α x y : ℝ} (hα : 1 ≤ α) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y ^ α - x ^ α ≤ α * (y - x) := by
  rcases eq_or_lt_of_le (le_trans hx hxy) with hy0 | hy0
  · have : x = 0 := by linarith
    subst this; rw [← hy0]; simp
  have hs : -1 ≤ x / y - 1 := by have := div_nonneg hx hy0.le; linarith
  have hb := one_add_mul_self_le_rpow_one_add hs hα
  rw [show 1 + (x / y - 1) = x / y by ring, Real.div_rpow hx hy0.le] at hb
  have hyα : 0 < y ^ α := Real.rpow_pos_of_pos hy0 α
  have hyαle : y ^ α ≤ y := by
    calc y ^ α ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hy0 hy hα
      _ = y := Real.rpow_one y
  rw [le_div_iff₀ hyα] at hb
  have hr : y ^ α * (x / y - 1) = (y ^ α / y) * (x - y) := by field_simp
  have hr1 : y ^ α / y ≤ 1 := by rw [div_le_one hy0]; exact hyαle
  have hr0 : 0 ≤ y ^ α / y := div_nonneg hyα.le hy0.le
  have : (y ^ α / y) * (x - y) ≥ (x - y) := by nlinarith
  nlinarith
lemma conc_bound {α x y : ℝ} (hα0 : 0 < α) (hα : α ≤ 1) (hx : 1 / 2 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) : y ^ α - x ^ α ≤ 2 * α * (y - x) := by
  have hx0 : 0 < x := by linarith
  have hs : -1 ≤ y / x - 1 := by have := div_nonneg (by linarith : (0:ℝ) ≤ y) hx0.le; linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hα0.le hα
  rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow (by linarith) hx0.le] at hb
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have hxα1 : x ^ α ≤ 1 := Real.rpow_le_one hx0.le (by linarith) hα0.le
  rw [div_le_iff₀ hxα] at hb
  have hr : (1 + α * (y / x - 1)) * x ^ α = x ^ α + α * (x ^ α / x) * (y - x) := by
    field_simp
  have hr1 : x ^ α / x ≤ 2 := by
    rw [div_le_iff₀ hx0]; linarith
  have hr0 : 0 ≤ x ^ α / x := div_nonneg hxα.le hx0.le
  have h5 : α * (x ^ α / x) * (y - x) ≤ α * 2 * (y - x) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_left hr1 hα0.le
  linarith
lemma bern_low {α δ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    1 + α * δ / 2 ≤ (1 + δ) ^ α := by
  have h1 := rpow_one_add_le_one_add_mul_self (s := δ) (by linarith) (p := 1 - α) (by linarith)
    (by linarith)
  have hpos : 0 < (1 + δ) ^ (1 - α) := Real.rpow_pos_of_pos (by linarith) _
  have hmul : (1 + δ) ^ α * (1 + δ) ^ (1 - α) = 1 + δ := by
    rw [← Real.rpow_add (by linarith)]; simp
  have : (1 + α * δ / 2) * (1 + (1 - α) * δ) ≤ 1 + δ := by
    nlinarith [mul_nonneg (mul_nonneg hα0.le hδ0) (by nlinarith : (0:ℝ) ≤ 1 - (1 - α) * δ)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 1 + α * δ / 2)]
lemma case_gt (k : ℕ) (hk : 1 ≤ k) (α δ a : ℝ) (hα : 1 < α) (ha0 : 0 < a) (ha : a ≤ 1 / 16)
    (hau : a ^ α = (k : ℝ) ^ (1 - α)) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 < ∑ i, tvec k a i ^ α ∧
      (1 + α / 8 * δ) * ∑ i, tvec k a i ^ α ≤ ∑ i, tvec k (a * (1 + δ)) i ^ α := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Fsum_eq k hk α a (by linarith), Fsum_eq k hk α (a * (1 + δ)) (by nlinarith)]
  set u := (k : ℝ) ^ (1 - α) with hudef
  have hu : 0 < u := Real.rpow_pos_of_pos hk' _
  rw [Real.mul_rpow ha0.le (by linarith), hau]
  have hB := one_add_mul_self_le_rpow_one_add (s := δ) (by linarith) hα.le
  have hC := conv_bound (α := α) (x := 1 - a * (1 + δ)) (y := 1 - a) hα.le (by nlinarith)
    (by nlinarith) (by linarith)
  have hX1 : (1 - a) ^ α ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  have hX0 : 0 ≤ (1 - a) ^ α := Real.rpow_nonneg (by linarith) _
  constructor
  · positivity
  · have hinner : (1 + α / 8 * δ) * (1 + (1 - a) ^ α) ≤ (1 + δ) ^ α + (1 - a * (1 + δ)) ^ α := by
      have h1 : (1 + α / 8 * δ) * (1 + (1 - a) ^ α) ≤ 1 + (1 - a) ^ α + α * δ / 4 := by
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ α) hδ0]
      have h2 : α * ((1 - a) - (1 - a * (1 + δ))) ≤ α * δ / 16 := by
        have : (1 - a) - (1 - a * (1 + δ)) = a * δ := by ring
        rw [this]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ α) hδ0]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ α) hδ0]
    have := mul_le_mul_of_nonneg_left hinner hu.le
    nlinarith
lemma case_lt (k : ℕ) (hk : 1 ≤ k) (α δ b : ℝ) (hα0 : 0 < α) (hα : α < 1) (hb0 : 0 < b)
    (hb : b ≤ 1 / 16) (hbu : (k : ℝ) ^ (1 - α) * b ^ α = 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 < ∑ i, tvec k (1 - b) i ^ α ∧
      (1 + α / 8 * δ) * ∑ i, tvec k (1 - b) i ^ α ≤ ∑ i, tvec k (1 - b * (1 + δ)) i ^ α := by
  rw [Fsum_eq k hk α _ (by linarith), Fsum_eq k hk α _ (by nlinarith), sub_sub_cancel,
    sub_sub_cancel, Real.mul_rpow hb0.le (by linarith), ← mul_assoc, hbu, one_mul]
  have hB := bern_low hα0 hα.le hδ0 hδ1
  have hC := conc_bound (α := α) (x := 1 - b * (1 + δ)) (y := 1 - b) hα0 hα.le (by nlinarith)
    (by nlinarith) (by linarith)
  have hX1 : (1 - b) ^ α ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hα0.le
  have hX0 : 0 ≤ (1 - b) ^ α := Real.rpow_nonneg (by linarith) _
  constructor
  · positivity
  · have h1 : (1 + α / 8 * δ) * ((1 - b) ^ α + 1) ≤ (1 - b) ^ α + 1 + α * δ / 4 := by
      nlinarith [mul_nonneg hα0.le hδ0]
    have h2 : 2 * α * ((1 - b) - (1 - b * (1 + δ))) ≤ α * δ / 8 := by
      have : (1 - b) - (1 - b * (1 + δ)) = b * δ := by ring
      rw [this]; nlinarith [mul_nonneg hα0.le hδ0]
    nlinarith [mul_nonneg hα0.le hδ0]
lemma exp_fifth : Real.exp (1 / 5) < 13 / 9 := by
  by_contra h
  push Not at h
  have h5 : (13 / 9 : ℝ) ^ 5 ≤ Real.exp (1 / 5) ^ 5 := pow_le_pow_left₀ (by norm_num) h 5
  rw [← Real.exp_nat_mul] at h5
  norm_num at h5
  have := Real.exp_one_lt_d9
  linarith
lemma finish {k n : ℕ} (hk : 1 ≤ k) (A : Estimator (Word (k + 1) n)) (α ε : ℝ) (hα0 : 0 < α)
    (hα1 : α ≠ 1) (m₀ m₁ : ℝ) (h0 : 0 < m₀) (h1 : m₀ < 1) (hm1 : 0 ≤ m₁) (hm1' : m₁ ≤ 1)
    (hsep : 2 * ε < |Real.log (∑ i, tvec k m₀ i ^ α) / (1 - α) -
      Real.log (∑ i, tvec k m₁ i ^ α) / (1 - α)|)
    (hchi : (n : ℝ) * ((m₁ - m₀) ^ 2 / (m₀ * (1 - m₀))) ≤ 1 / 5) :
    ∃ p : Law (k + 1),
      successProbability (multinomialLaw n p) A (entropy α p) ε < (2 / 3 : ℝ≥0∞) := by
  let p : Law (k + 1) := ⟨tvec k m₀, tvec_isLaw k hk m₀ h0.le h1.le⟩
  let q : Law (k + 1) := ⟨tvec k m₁, tvec_isLaw k hk m₁ hm1 hm1'⟩
  have hp : ∀ i, 0 < p.val i := fun i => tvec_pos k hk m₀ h0 h1 i
  have hsep' : 2 * ε < |entropy α p - entropy α q| := by
    rw [entropy_eq α hα0 hα1, entropy_eq α hα0 hα1]; exact hsep
  have hchi' : (∑ i, q.val i ^ 2 / p.val i) ^ n < 13 / 9 := by
    show (∑ i, tvec k m₁ i ^ 2 / tvec k m₀ i) ^ n < 13 / 9
    rw [chi_eq k hk m₀ m₁ h0 h1]
    set x := (m₁ - m₀) ^ 2 / (m₀ * (1 - m₀))
    have hx0 : 0 ≤ x := div_nonneg (sq_nonneg _) (mul_nonneg h0.le (by linarith))
    calc (1 + x) ^ n ≤ Real.exp x ^ n := by
          apply pow_le_pow_left₀ (by linarith); linarith [Real.add_one_le_exp x]
      _ = Real.exp (n * x) := (Real.exp_nat_mul x n).symm
      _ ≤ Real.exp (1 / 5) := Real.exp_le_exp.2 hchi
      _ < 13 / 9 := exp_fifth
  rcases lecam A p q hp _ _ ε hsep' hchi' with h | h
  · exact ⟨p, h⟩
  · exact ⟨q, h⟩
end PARAMaux
open PARAMaux in
theorem solution (α : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ n : ℕ, (n : ℝ) < c * rateB α d ε →
      ∀ A : Estimator (Word d n), ∃ p : Law d,
        successProbability (multinomialLaw n p) A (entropy α p) ε < (2 / 3 : ℝ≥0∞) := by
  set γ : ℝ := |1 - 1 / α| with hγdef
  have hinv : 1 / α ≠ 1 := by
    intro h; apply hα1; field_simp at h; linarith
  have hγ : 0 < γ := abs_pos.2 (sub_ne_zero.2 (Ne.symm hinv))
  set K : ℝ := 32 * |1 - α| / α + 1 with hKdef
  have hK1 : 1 ≤ K := by have : 0 ≤ 32 * |1 - α| / α := by positivity
                         linarith
  set κ : ℝ := α / 8 with hκdef
  have hκ : 0 < κ := by positivity
  set ε₀ : ℝ := 1 / (K * (1 + κ)) with hε₀def
  have h2γ : 0 < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
  set c : ℝ := 1 / (10 * (2 : ℝ) ^ γ * K ^ 2) with hcdef
  refine ⟨c, by positivity, Nat.ceil ((16 : ℝ) ^ (1 / γ)) + 2, by omega, ε₀, by positivity, ?_, ?_⟩
  · rw [hε₀def, div_le_one (by positivity)]; nlinarith
  intro d hd ε hε hεle n hn A
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hkc : (16 : ℝ) ^ (1 / γ) ≤ k := by
    have h1 : Nat.ceil ((16 : ℝ) ^ (1 / γ)) ≤ k := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  set s : ℝ := (k : ℝ) ^ (-γ) with hsdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hkpos _
  have hs16 : s ≤ 1 / 16 := by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 16) (1 / γ))
      hkc (by linarith : -γ ≤ 0)
    rw [← Real.rpow_mul (by norm_num), show 1 / γ * -γ = -1 by field_simp,
      Real.rpow_neg_one] at h1
    simpa [hsdef] using h1
  set δ : ℝ := K * ε with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hKε : K * ε ≤ 1 / (1 + κ) := by
    have := mul_le_mul_of_nonneg_left hεle (by linarith : (0:ℝ) ≤ K)
    rw [hε₀def] at this
    calc K * ε ≤ K * (1 / (K * (1 + κ))) := this
      _ = 1 / (1 + κ) := by field_simp
  have hδ1 : δ ≤ 1 := by
    have : 1 / (1 + κ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hκδ0 : 0 ≤ κ * δ := by positivity
  have hκδ1 : κ * δ ≤ 1 := by
    have h1 : κ * δ ≤ κ * (1 / (1 + κ)) := mul_le_mul_of_nonneg_left hKε hκ.le
    have h2 : κ * (1 / (1 + κ)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]; linarith
    linarith
  have hgapε : 2 * |1 - α| * ε < κ * δ / 2 := by
    have : κ * δ / 2 = 2 * |1 - α| * ε + α * ε / 16 := by
      simp only [hκdef, hδdef, hKdef]; field_simp; ring
    rw [this]; have := mul_pos hα hε; linarith
  have hrate : (n : ℝ) * ε ^ 2 ≤ c * ((k : ℝ) + 1) ^ γ := by
    have h1 : rateB α (k + 1) ε = ((k : ℝ) + 1) ^ γ / ε ^ 2 := by
      unfold rateB; push_cast; rfl
    rw [h1] at hn
    have hε2 : 0 < ε ^ 2 := by positivity
    have := (lt_div_iff₀ hε2).1 (by rw [mul_div_assoc'] at hn; exact hn)
    linarith
  have hsd : s * ((k : ℝ) + 1) ^ γ ≤ (2 : ℝ) ^ γ := by
    rw [hsdef, Real.rpow_neg hkpos.le, ← div_eq_inv_mul, ← Real.div_rpow (by linarith) hkpos.le]
    apply Real.rpow_le_rpow (by positivity) _ hγ.le
    rw [div_le_iff₀ hkpos]; linarith
  have hnchi : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * s * δ ^ 2 → (n : ℝ) * x ≤ 1 / 5 := by
    intro x hx0 hx
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (n : ℝ) * x ≤ n * (2 * s * δ ^ 2) := mul_le_mul_of_nonneg_left hx hn0
      _ = 2 * s * K ^ 2 * (n * ε ^ 2) := by rw [hδdef]; ring
      _ ≤ 2 * s * K ^ 2 * (c * ((k : ℝ) + 1) ^ γ) :=
          mul_le_mul_of_nonneg_left hrate (by positivity)
      _ = 2 * K ^ 2 * c * (s * ((k : ℝ) + 1) ^ γ) := by ring
      _ ≤ 2 * K ^ 2 * c * (2 : ℝ) ^ γ := mul_le_mul_of_nonneg_left hsd (by positivity)
      _ = 1 / 5 := by rw [hcdef]; field_simp; ring
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · 
    have hγeq : γ = 1 / α - 1 := by
      rw [hγdef, abs_of_neg]; · ring
      have : 1 < 1 / α := by rw [lt_div_iff₀ hα]; linarith
      linarith
    have hbu : (k : ℝ) ^ (1 - α) * s ^ α = 1 := by
      rw [hsdef, ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos]
      rw [show 1 - α + -γ * α = 0 by rw [hγeq]; field_simp; ring, Real.rpow_zero]
    obtain ⟨hFp, hFq⟩ := case_lt k hk α δ s hα hlt hs0 hs16 hbu hδ0 hδ1
    refine finish hk A α ε hα hα1 (1 - s) (1 - s * (1 + δ)) (by linarith) (by linarith)
      (by nlinarith) (by nlinarith) (gap hα1 hFp hFq hκδ0 hκδ1 hgapε) ?_
    apply hnchi _ (div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith)))
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have : (1 - s * (1 + δ) - (1 - s)) ^ 2 = s ^ 2 * δ ^ 2 := by ring
    rw [this, show (1 - (1 - s)) = s by ring]
    have h := mul_nonneg (by positivity : (0:ℝ) ≤ s ^ 2 * δ ^ 2) (by linarith : (0:ℝ) ≤ 1 - 2 * s)
    have e : 2 * s * δ ^ 2 * ((1 - s) * s) - s ^ 2 * δ ^ 2 = s ^ 2 * δ ^ 2 * (1 - 2 * s) := by ring
    linarith
  · 
    have hγeq : γ = 1 - 1 / α := by
      rw [hγdef, abs_of_pos]
      have : 1 / α < 1 := by rw [div_lt_one hα]; exact hgt
      linarith
    have hau : s ^ α = (k : ℝ) ^ (1 - α) := by
      rw [hsdef, ← Real.rpow_mul hkpos.le]
      congr 1; rw [hγeq]; field_simp; ring
    obtain ⟨hFp, hFq⟩ := case_gt k hk α δ s hgt hs0 hs16 hau hδ0 hδ1
    refine finish hk A α ε hα hα1 s (s * (1 + δ)) hs0 (by linarith)
      (mul_nonneg hs0.le (by linarith))
      (by have := mul_le_mul hs16 (by linarith : 1 + δ ≤ 2) (by linarith) (by norm_num); linarith)
      (gap hα1 hFp hFq hκδ0 hκδ1 hgapε) ?_
    apply hnchi _ (div_nonneg (sq_nonneg _) (mul_nonneg hs0.le (by linarith)))
    rw [div_le_iff₀ (mul_pos hs0 (by linarith))]
    have : (s * (1 + δ) - s) ^ 2 = s ^ 2 * δ ^ 2 := by ring
    rw [this]
    have h := mul_nonneg (by positivity : (0:ℝ) ≤ s ^ 2 * δ ^ 2) (by linarith : (0:ℝ) ≤ 1 - 2 * s)
    have e : 2 * s * δ ^ 2 * (s * (1 - s)) - s ^ 2 * δ ^ 2 = s ^ 2 * δ ^ 2 * (1 - 2 * s) := by ring
    linarith
