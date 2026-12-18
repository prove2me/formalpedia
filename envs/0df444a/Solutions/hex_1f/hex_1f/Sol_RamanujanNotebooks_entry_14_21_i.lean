-- Prove2me | solution 1 for RamanujanNotebooks.entry_14_21_i
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T05:52:46.609078+00:00
-- url     : https://prove2.me/submissions/59036cc3-f266-452d-b1e9-b2211afa8446

import Mathlib

namespace RamanujanOdd

open scoped Real UpperHalfPlane ArithmeticFunction.sigma
open Complex EisensteinSeries ArithmeticFunction

noncomputable section

private def lam (a : ℝ) (s : ℤ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) ^ s / (Real.exp (2 * a * ((k : ℝ) + 1)) - 1)

private def value (a : ℝ) (n : ℤ) : ℝ :=
  (riemannZeta (2 * (n : ℂ) + 1)).re / 2 + lam a (-(2 * n + 1))

variable {a b : ℝ}

private lemma q_lt (ha : 0 < a) : ‖Real.exp (-(2 * a))‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
  linarith

private lemma lam_eq (a : ℝ) (r k : ℕ) :
    (k : ℝ) ^ r / (Real.exp (2 * a * k) - 1) =
      (k : ℝ) ^ r * Real.exp (-(2 * a)) ^ k / (1 - Real.exp (-(2 * a)) ^ k) := by
  have he := (Real.exp_pos (2 * a * k)).ne'
  rw [← Real.exp_nat_mul, show (k : ℝ) * -(2 * a) = -(2 * a * k) by ring, Real.exp_neg,
    ← div_eq_mul_inv, show 1 - (Real.exp (2 * a * k))⁻¹ =
      (Real.exp (2 * a * k) - 1) / Real.exp (2 * a * k) by rw [sub_div, div_self he, one_div],
    div_div_div_cancel_right₀ he]

private lemma lam_sum (ha : 0 < a) (s : ℤ) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ s /
      (Real.exp (2 * a * ((k : ℝ) + 1)) - 1)) (lam a s) := by
  apply Summable.hasSum
  have hq := summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℝ) s.toNat (q_lt ha)
  have h := (summable_nat_add_iff 1).mpr hq
  simp_rw [← lam_eq, Nat.cast_add, Nat.cast_one] at h
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) h
  · have : 0 < Real.exp (2 * a * ((k : ℝ) + 1)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    positivity
  · apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr
      (Real.one_lt_exp_iff.mpr (by positivity)).le)
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by simp) (by omega)

private def axis (a : ℝ) (ha : 0 < a) : ℍ :=
  ⟨↑(a / π) * I, by simpa using div_pos ha Real.pi_pos⟩

private lemma axis_exp (ha : 0 < a) :
    cexp (2 * π * I * axis a ha) = ↑(Real.exp (-(2 * a))) := by
  rw [ofReal_exp]
  congr 1
  change 2 * (π : ℂ) * I * (↑(a / π) * I) = _
  push_cast
  rw [mul_mul_mul_comm, I_mul_I]
  field_simp

-- The partial fraction expansion of coth, in the two reciprocal scales.
private lemma coth_sum (ha : 0 < a) (hab : a * b = π ^ 2)
    {m : ℝ} (hm : 0 < m) :
    1 / 2 + 1 / (Real.exp (2 * a * m) - 1) =
      1 / (2 * a * m) + ∑' j : ℕ, m / (a * m ^ 2 + b * ((j : ℝ) + 1) ^ 2) := by
  let z := axis (a * m) (mul_pos ha hm)
  have hz := UpperHalfPlane.coe_mem_integerComplement z
  let c : ℂ := -2 * π * I
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcot : (π : ℂ) * cot (π * z) =
      c * ↑(1 / 2 + 1 / (Real.exp (2 * a * m) - 1) : ℝ) := by
    have he : (↑(Real.exp (2 * a * m)) : ℂ) - 1 ≠ 0 := by
      exact_mod_cast (sub_pos.mpr (Real.one_lt_exp_iff.mpr
        (show 0 < 2 * a * m by positivity))).ne'
    rw [cot_pi_eq_exp_ratio, axis_exp, ← mul_assoc, Real.exp_neg]
    simp only [ofReal_inv, ofReal_add, ofReal_div, ofReal_one, ofReal_ofNat, ofReal_sub]
    have he' : (↑(Real.exp (2 * a * m)) : ℂ) ≠ 0 := by simp
    unfold c
    field_simp
    simp [I_sq]
    ring
  have hzero : 1 / (z : ℂ) = c * ↑(1 / (2 * a * m) : ℝ) := by
    change 1 / (↑(a * m / π) * I) = -2 * (π : ℂ) * I * _
    push_cast
    field_simp
    simp [I_sq]
  have hterm (j : ℕ) :
      cotTerm z j = c * ↑(m / (a * m ^ 2 + b * ((j : ℝ) + 1) ^ 2) : ℝ) := by
    rw [cotTerm_identity hz, ← sq_sub_sq]
    have hd : (z : ℂ) ^ 2 - ((j : ℂ) + 1) ^ 2 =
        - (↑a / (π : ℂ) ^ 2) * ↑(a * m ^ 2 + b * ((j : ℝ) + 1) ^ 2 : ℝ) := by
      change (↑(a * m / π) * I) ^ 2 - _ = _
      rw [mul_pow, I_sq]
      push_cast
      have h : (a : ℂ) * b = π ^ 2 := by exact_mod_cast hab
      field_simp
      linear_combination ((j : ℂ) + 1) ^ 2 * h
    rw [hd, ofReal_div, div_eq_mul_inv (m : ℂ), one_div, mul_inv_rev]
    change 2 * (↑(a * m / π) * I) * _ = -2 * (π : ℂ) * I * _
    rw [ofReal_div, ofReal_mul]
    field_simp
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ hc
  rw [← hcot, ofReal_add, mul_add, ← hzero, ofReal_tsum, ← tsum_mul_left, ← sub_eq_iff_eq_add']
  exact (cot_series_rep' hz).trans (tsum_congr hterm)

-- The missing zero row and column will use moment t 0 = 1/2.
private def moment (t : ℝ) (k : ℕ) : ℝ :=
  (2 ^ 2 * t) ^ k * (bernoulli (2 * k) : ℝ) / (2 * k).factorial / 2

private def weight (a : ℝ) (i : ℕ) := a * ((i : ℝ) + 1) ^ 2

private lemma weight_pos (ha : 0 < a) (i : ℕ) : 0 < weight a i := by
  unfold weight
  positivity

private lemma moment_sum (ha : 0 < a) (hab : a * b = π ^ 2)
    (s : ℝ) {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun i : ℕ => (s / weight a i) ^ k) (-moment (-s * b) k) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat hk)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_pow
    (show 2 * k ≠ 0 by omega), div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  have hp : (2 : ℝ) ^ (2 * k - 1) = 2 ^ (2 * k) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ, Nat.sub_add_cancel (by omega)]
  convert! (h.mul_left ((s / a) ^ k)) using 1
  · funext i
    simp only [weight, div_pow, mul_pow, pow_mul]
    ring
  · unfold moment
    rw [hp, pow_mul π, ← hab, pow_mul (2 : ℝ) 2, pow_succ (-1 : ℝ)]
    simp only [div_pow, mul_pow, neg_eq_neg_one_mul s]
    field_simp

private lemma odd_sum {r : ℕ} (hr : 1 < r) :
    HasSum (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ r) (riemannZeta r).re := by
  have h := (hasSum_nat_add_iff' 1).mpr (Real.summable_one_div_nat_pow.mpr hr).hasSum
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_pow
    (show r ≠ 0 by omega), div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  rw [zeta_nat_eq_tsum_of_gt_one hr, show (∑' i : ℕ, 1 / (i : ℂ) ^ r) =
      ↑(∑' i : ℕ, 1 / (i : ℝ) ^ r) by simp [ofReal_tsum], ofReal_re]
  exact h

private def kernel (a b s : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (s / weight a p.1) ^ n / (weight a p.1 + weight b p.2)

private lemma kernel_summable (ha : 0 < a) (hb : 0 < b) (hab : a * b = π ^ 2)
    (s : ℝ) {n : ℕ} (hn : n ≠ 0) : Summable (kernel a b s n) := by
  apply Summable.of_norm_bounded (summable_mul_of_summable_norm
    (moment_sum ha hab s hn).summable.norm.norm
    (moment_sum hb ((mul_comm b a).trans hab) 1 one_ne_zero).summable.norm.norm)
  intro p
  have hx := weight_pos ha p.1
  have hy := weight_pos hb p.2
  simp only [kernel, norm_div, pow_one, norm_one, Real.norm_eq_abs, abs_of_pos hy,
    abs_of_pos (add_pos hx hy), mul_one_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hy (le_add_of_nonneg_left hx.le)

private lemma scaled_value (ha : 0 < a) (hb : 0 < b) (hab : a * b = π ^ 2)
    {s : ℝ} (hs : s ^ 2 = 1) {n : ℕ} (hn : n ≠ 0) :
    (s / a) ^ n * value a n =
      s * (-moment (-s * b) (n + 1)) / 2 + ∑' p, kernel a b s n p := by
  have hz := odd_sum (show 1 < 2 * n + 1 by omega)
  push_cast at hz
  have hk := kernel_summable ha hb hab s hn
  rw [hk.tsum_prod, value, Int.cast_natCast]
  have hd := ((moment_sum ha hab s (Nat.succ_ne_zero n)).mul_left s).div_const 2
  refine (((hz.div_const 2).add (lam_sum ha (-(2 * (n : ℤ) + 1)))).mul_left
    ((s / a) ^ n)).unique ((hd.add hk.prod.hasSum).congr_fun ?_)
  intro i
  let m := (i : ℝ) + 1
  have hm : 0 < m := by unfold m; positivity
  rw [show 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  change (s / a) ^ n * (1 / m ^ (2 * n + 1) / 2 +
    (m ^ (2 * n + 1))⁻¹ / (Real.exp (2 * a * m) - 1)) = _
  rw [show s * (s / weight a i) ^ (n + 1) = (s / weight a i) ^ n / weight a i by
    rw [pow_succ, mul_left_comm, ← mul_div_assoc, ← sq, hs, mul_one_div]]
  calc
    _ = (s / a) ^ n / m ^ (2 * n + 1) *
        (1 / 2 + 1 / (Real.exp (2 * a * m) - 1)) := by ring
    _ = _ := by
      rw [coth_sum ha hab hm, mul_add, ← tsum_mul_left]
      congr 1
      · change _ = (s / (a * m ^ 2)) ^ n / (a * m ^ 2) / 2
        rw [pow_succ m, pow_mul]
        simp only [div_pow, mul_pow]
        field_simp
      · apply tsum_congr
        intro j
        change _ = (s / (a * m ^ 2)) ^ n / (a * m ^ 2 + b * ((j : ℝ) + 1) ^ 2)
        rw [pow_succ m, pow_mul]
        simp only [div_pow, mul_pow]
        field_simp

private lemma divided_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    (1 / x) ^ n / (x + y) - (-1 / y) ^ n / (y + x) =
      -(∑ i ∈ Finset.range n, (1 / x) ^ (i + 1) * (-1 / y) ^ (n - i)) := by
  rw [add_comm y x, ← sub_div, ← geom_sum₂_mul, mul_div_assoc,
    show (1 / x - -1 / y) / (x + y) = -(1 / x * (-1 / y)) by field_simp; ring,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show n - i = n - 1 - i + 1 by omega, pow_succ, pow_succ (-1 / y)]
  ring

private lemma product_sum {f g : ℕ → ℝ} {x y : ℝ} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (x * y) :=
  hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g) hf.summable.norm hg.summable.norm)

private lemma kernel_sub (ha : 0 < a) (hb : 0 < b) (hab : a * b = π ^ 2)
    {n : ℕ} (hn : n ≠ 0) :
    (∑' p, kernel a b 1 n p) - (∑' p, kernel b a (-1) n p) =
      -(∑ i ∈ Finset.range n, moment (-b) (i + 1) * moment a (n - i)) := by
  have hba := (mul_comm b a).trans hab
  have hprod (i : ℕ) (hi : i ∈ Finset.range n) :
      HasSum (fun p : ℕ × ℕ =>
        (1 / weight a p.1) ^ (i + 1) * (-1 / weight b p.2) ^ (n - i))
        (moment (-b) (i + 1) * moment a (n - i)) := by
    have h₁ := moment_sum ha hab 1 (Nat.succ_ne_zero i)
    have h₂ := moment_sum hb hba (-1) (show n - i ≠ 0 by
      rw [Finset.mem_range] at hi; omega)
    simpa only [neg_one_mul, neg_neg, one_mul, neg_mul_neg] using product_sum h₁ h₂
  have h₁ := (kernel_summable ha hb hab 1 hn).hasSum
  have h₂ := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (kernel_summable hb ha hba (-1) hn).hasSum
  refine (h₁.sub h₂).unique ((hasSum_sum hprod).neg.congr_fun fun p => ?_)
  exact divided_difference (weight_pos ha p.1) (weight_pos hb p.2) n

private def correction (a b : ℝ) (n : ℤ) : ℝ :=
  (2 : ℝ) ^ (2 * n) * ∑ k ∈ Finset.range (n + 2).toNat,
    (-1 : ℝ) ^ k * (bernoulli (2 * k) : ℝ) / (Nat.factorial (2 * k) : ℝ) *
      (bernoulli (2 * n + 2 - 2 * (k : ℤ)).toNat : ℝ) /
      (Nat.factorial (2 * n + 2 - 2 * (k : ℤ)).toNat : ℝ) *
      a ^ (n + 1 - (k : ℤ)) * b ^ k

private lemma correction_eq (a b : ℝ) (n : ℕ) :
    correction a b n = ∑ k ∈ Finset.range (n + 2),
      moment (-b) k * moment a (n + 1 - k) := by
  unfold correction
  rw [show ((n : ℤ) + 2).toNat = n + 2 by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  let j := n + 1 - k
  have hj : k + j = n + 1 := by unfold j; omega
  have hp : (2 : ℝ) ^ (2 * n) = (2 ^ 2) ^ k * (2 ^ 2) ^ j / 4 := by
    rw [← pow_add, hj, pow_succ, pow_mul]
    ring
  rw [show (2 * (n : ℤ) + 2 - 2 * (k : ℤ)).toNat = 2 * j by omega,
    show (n : ℤ) + 1 - (k : ℤ) = (j : ℤ) by omega, zpow_natCast,
    show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by omega, zpow_natCast, hp]
  simp only [moment, mul_pow, neg_eq_neg_one_mul b, j]
  ring

private lemma positive_case (ha : 0 < a) (hb : 0 < b) (hab : a * b = π ^ 2)
    {n : ℕ} (hn : n ≠ 0) :
    a ^ (-(n : ℤ)) * value a n = (-b) ^ (-(n : ℤ)) * value b n - correction a b n := by
  have h₁ := scaled_value ha hb hab (s := 1) (by norm_num) hn
  have h₂ := scaled_value hb ha ((mul_comm b a).trans hab) (s := -1) (by norm_num) hn
  have h₃ := kernel_sub ha hb hab hn
  have hzero (t : ℝ) : moment t 0 = 1 / 2 := by simp [moment]
  rw [correction_eq, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.sub_self, hzero, zpow_neg,
    zpow_natCast, ← inv_pow, inv_neg, neg_div, one_div, neg_one_mul, neg_neg, one_mul] at h₁ h₂ ⊢
  linarith

-- At negative indices the Lambert series is the nonconstant part of an
-- Eisenstein series on the imaginary axis.
private lemma lam_sigma (ha : 0 < a) (r : ℕ) :
    (lam a r : ℂ) = ∑' n : ℕ+, (σ r n : ℂ) *
      cexp (2 * π * I * axis a ha) ^ (n : ℕ) := by
  rw [← tsum_pow_div_one_sub_eq_tsum_sigma (UpperHalfPlane.norm_exp_two_pi_I_lt_one _),
    axis_exp, tsum_pnat_eq_tsum_succ (f := fun k : ℕ =>
      (k : ℂ) ^ r * (↑(Real.exp (-(2 * a))) : ℂ) ^ k /
        (1 - (↑(Real.exp (-(2 * a))) : ℂ) ^ k)), lam, ofReal_tsum]
  apply tsum_congr
  intro i
  rw [zpow_natCast]
  have h := congrArg ((↑) : ℝ → ℂ) (lam_eq a r (i + 1))
  simpa only [Nat.cast_add, Nat.cast_one, ofReal_div, ofReal_pow, ofReal_mul, ofReal_sub,
    ofReal_one, ofReal_natCast, ofReal_add] using h

private lemma value_neg (a : ℝ) {m : ℕ} (hm : 0 < m) :
    (value a (-(m : ℤ)) : ℂ) =
      -(bernoulli (2 * m) : ℂ) / ((2 * m : ℕ) : ℂ) / 2 + ↑(lam a ((2 * m - 1 : ℕ) : ℤ)) := by
  have hr : 2 * m - 1 + 1 = 2 * m := by omega
  have harg : 2 * ((-(m : ℤ)) : ℂ) + 1 = -((2 * m - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast
    ring
  have hz : riemannZeta (2 * ((-(m : ℤ)) : ℂ) + 1) =
      ↑(-(bernoulli (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) : ℝ) := by
    rw [harg, riemannZeta_neg_nat_eq_bernoulli', ← Nat.cast_one (R := ℂ), ← Nat.cast_add, hr,
      ← bernoulli_eq_bernoulli'_of_ne_one (by omega : 2 * m ≠ 1)]
    push_cast
    rfl
  rw [value, Int.cast_neg, hz, ofReal_re,
    show -(2 * -(m : ℤ) + 1) = ((2 * m - 1 : ℕ) : ℤ) by omega]
  push_cast
  rfl

private lemma S_axis (ha : 0 < a) (hb : 0 < b) (hab : a * b = π ^ 2) :
    ModularGroup.S • axis a ha = axis b hb := by
  rw [UpperHalfPlane.modular_S_smul]
  apply UpperHalfPlane.ext
  change (-(↑(a / π) * I))⁻¹ = ↑(b / π) * I
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h : (a : ℂ) * b = π ^ 2 := by exact_mod_cast hab
  push_cast
  field_simp
  simp [I_sq, h]

private lemma axis_sq (ha : 0 < a) (hb : 0 < b) (hab : a * b = π ^ 2) :
    (axis a ha : ℂ) ^ 2 = (a : ℂ) / -b := by
  change (↑(a / π) * I) ^ 2 = _
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h : (a : ℂ) * b = π ^ 2 := by exact_mod_cast hab
  rw [mul_pow, I_sq, ofReal_div]
  field_simp
  linear_combination -(a : ℂ) * h

private lemma E_transform {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    ModularForm.E hk (ModularGroup.S • z) = (z : ℂ) ^ k * ModularForm.E hk z := by
  have h := SlashInvariantForm.slash_action_eqn''
    (Γ := (Matrix.SpecialLinearGroup.mapGL ℝ).range) (ModularForm.E hk)
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) ⟨ModularGroup.S, rfl⟩ z
  change ModularForm.E hk (ModularGroup.S • z) =
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) ↑z ^ (k : ℤ) *
        ModularForm.E hk z at h
  rw [ModularGroup.denom_apply] at h
  simpa [ModularGroup.S] using h

private lemma value_E (ha : 0 < a) {m : ℕ} (hk : 3 ≤ 2 * m) :
    (value a (-(m : ℤ)) : ℂ) = -(bernoulli (2 * m) : ℂ) / ((2 * m : ℕ) : ℂ) / 2 *
      ModularForm.E hk (axis a ha) := by
  have hB : (bernoulli (2 * m) : ℂ) ≠ 0 := by
    intro h
    have hz := riemannZeta_two_mul_nat (show m ≠ 0 by omega)
    rw [h, mul_zero, zero_div] at hz
    apply riemannZeta_ne_zero_of_one_lt_re _ hz
    simp
    exact_mod_cast (show 1 < 2 * m by omega)
  have hw : ((2 * m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * m ≠ 0 by omega)
  rw [value_neg a (by omega : 0 < m), lam_sigma ha, q_expansion_bernoulli hk (even_two_mul m)]
  simp_rw [zpow_natCast]
  field_simp
  ring

private lemma negative_case (ha : 0 < a) (hb : 0 < b) (hab : a * b = π ^ 2)
    {m : ℕ} (hm : 2 ≤ m) :
    a ^ (- -(m : ℤ)) * value a (-(m : ℤ)) =
      (-b) ^ (- -(m : ℤ)) * value b (-(m : ℤ)) - correction a b (-(m : ℤ)) := by
  have hc : correction a b (-(m : ℤ)) = 0 := by
    simp [correction, show (-(m : ℤ) + 2).toNat = 0 by omega]
  have hk : 3 ≤ 2 * m := by omega
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [hc, sub_zero, neg_neg, zpow_natCast, zpow_natCast]
  apply Complex.ofReal_injective
  rw [ofReal_mul, ofReal_mul, ofReal_pow, ofReal_pow, ofReal_neg, value_E ha hk,
    value_E hb hk, ← S_axis ha hb hab, E_transform, pow_mul _ 2, axis_sq ha hb hab, div_pow]
  field_simp
  rw [mul_div_mul_right _ _ (pow_ne_zero m (neg_ne_zero.mpr hb'))]

private lemma G2_value (ha : 0 < a) :
    G2 (axis a ha) = -8 * (π : ℂ) ^ 2 * value a (-1) := by
  have h := value_neg a (show 0 < 1 by decide)
  norm_num [bernoulli_two] at h
  rw [G2_eq_tsum_cexp, riemannZeta_two, ← lam_sigma ha 1, h]
  norm_num
  ring

private lemma minus_one_case (ha : 0 < a) (hb : 0 < b) (hab : a * b = π ^ 2) :
    a * value a (-1) = -b * value b (-1) - 1 / 4 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : -2 * (π : ℂ) * I / axis a ha = -2 * (π : ℂ) ^ 2 / a := by
    change -2 * (π : ℂ) * I / (↑(a / π) * I) = _
    rw [ofReal_div]
    field_simp
  have h := G2_S_transform (axis a ha)
  rw [S_axis ha hb hab, axis_sq ha hb hab, inv_div, he, G2_value ha, G2_value hb] at h
  apply Complex.ofReal_injective
  push_cast
  apply mul_left_cancel₀ (show -8 * (π : ℂ) ^ 2 ≠ 0 by simp [Real.pi_ne_zero])
  linear_combination (norm := (field_simp; ring)) (a : ℂ) * h

end

end RamanujanOdd

open RamanujanOdd in
theorem solution(α β : ℝ) (n : ℤ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) (hn : n ≠ 0) :
    ∃ S T : ℝ,
      HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 * n + 1)) /
        (Real.exp (2 * α * ((k : ℝ) + 1)) - 1)) S ∧
      HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 * n + 1)) /
        (Real.exp (2 * β * ((k : ℝ) + 1)) - 1)) T ∧
      α ^ (-n) * ((riemannZeta (2 * (n : ℂ) + 1)).re / 2 + S) =
        (-β) ^ (-n) * ((riemannZeta (2 * (n : ℂ) + 1)).re / 2 + T)
          - (2 : ℝ) ^ (2 * n) * ∑ k ∈ Finset.range (n + 2).toNat,
              (-1 : ℝ) ^ k * (bernoulli (2 * k) : ℝ) / (Nat.factorial (2 * k) : ℝ) *
                (bernoulli (2 * n + 2 - 2 * (k : ℤ)).toNat : ℝ) /
                (Nat.factorial (2 * n + 2 - 2 * (k : ℤ)).toNat : ℝ) *
                α ^ (n + 1 - (k : ℤ)) * β ^ k := by
  refine ⟨_, _, lam_sum hα _, lam_sum hβ _, ?_⟩
  change α ^ (-n) * value α n = (-β) ^ (-n) * value β n - correction α β n
  rcases lt_or_gt_of_ne hn with h | h
  · by_cases h₁ : n = -1
    · subst n
      have hc : correction α β (-1) = 1 / 4 := by norm_num [correction]
      rw [hc, neg_neg, zpow_one, zpow_one]
      exact minus_one_case hα hβ hαβ
    obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 2 ≤ m ∧ n = -(m : ℤ) :=
      ⟨(-n).toNat, by omega, by omega⟩
    exact negative_case hα hβ hαβ hm
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, m ≠ 0 ∧ n = (m : ℤ) :=
      ⟨n.toNat, by omega, by omega⟩
    exact positive_case hα hβ hαβ hm
