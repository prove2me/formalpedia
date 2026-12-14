-- Prove2me | Definitions.hex_9b.hex_fd.Def_RNotes_P2M_PartI_theorem_13_8_5
-- name    : RNotes_P2M_PartI_theorem_13_8_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:34:55.732475+00:00
-- url     : https://prove2.me/theorems/9bfd66a1-82c0-53f7-923b-dc162fa786fa
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_8_5
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_8_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_8_5 of the rnote repository at d8d674d3.

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_22.hex_57.Def_RamanujanLostNotebook_PartI_ch13_ch13PBar
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ce.hex_87.Def_RNotes_PartI_Chapter03_Entry_3_2_15
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_8_5`

Title: Positive intervals of the barred family.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.8.5, p. 301.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (qPochR qPochR_multipliable qPochR_pos)

/-- `HasProd` for the complexified real q-product. -/
private theorem t1385_hasProd (a b : ℝ) (hb : |b| < 1) :
    HasProd (fun n : ℕ => 1 - (a : ℂ) * (b : ℂ) ^ n) (qPochR a b : ℂ) := by
  have h : HasProd (fun n : ℕ => 1 - a * b ^ n) (qPochR a b) :=
    (qPochR_multipliable a b hb).hasProd
  have hc := h.map Complex.ofRealHom Complex.continuous_ofReal
  first
  | simpa only [Function.comp_def, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow] using hc
  | simpa [Function.comp_def] using hc

private theorem t1385_cast (a b : ℝ) (hb : |b| < 1) :
    qPochInf (a : ℂ) (b : ℂ) = (qPochR a b : ℂ) :=
  (t1385_hasProd a b hb).tprod_eq

private theorem t1385_cast_pow (q : ℝ) (m n : ℕ) (hn : |q ^ n| < 1) :
    qPochInf ((q : ℂ) ^ m) ((q : ℂ) ^ n) =
      (qPochR (q ^ m) (q ^ n) : ℂ) := by
  have hc := t1385_cast (q ^ m) (q ^ n) hn
  simp only [Complex.ofReal_pow] at hc
  exact hc

/-- The Gaussian polynomial is a nonnegative real. -/
private theorem t1385_gauss (q : ℝ) (hq : 0 ≤ q) (n j : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ ch13Gaussian (q : ℂ) n j = (r : ℂ) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨1, by norm_num, by simp [ch13Gaussian]⟩
    | succ j => exact ⟨0, le_rfl, by simp [ch13Gaussian]⟩
  | succ n ih =>
    cases j with
    | zero => exact ⟨1, by norm_num, by simp [ch13Gaussian]⟩
    | succ j =>
      obtain ⟨u, hu, he⟩ := ih j
      obtain ⟨v, hv, hf⟩ := ih (j+1)
      refine ⟨u+q^(j+1)*v, add_nonneg hu (mul_nonneg (pow_nonneg hq _) hv), ?_⟩
      simp only [ch13Gaussian, he, hf, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_pow]

private theorem t1385_gauss_re_nonneg (q : ℝ) (hq : 0 ≤ q) (n j : ℕ) :
    0 ≤ (ch13Gaussian ((q : ℂ)^2) n j).re := by
  obtain ⟨r, hr, he⟩ := t1385_gauss (q^2) (sq_nonneg q) n j
  rw [show ((q^2:ℝ):ℂ) = (q:ℂ)^2 by simp] at he
  rw [he, Complex.ofReal_re]
  exact hr

private theorem t1385_gauss_real (q : ℝ) (hq : 0 ≤ q) (n j : ℕ) :
    ch13Gaussian ((q : ℂ)^2) n j = ((ch13Gaussian ((q : ℂ)^2) n j).re : ℂ) := by
  obtain ⟨r, hr, he⟩ := t1385_gauss (q^2) (sq_nonneg q) n j
  rw [show ((q^2:ℝ):ℂ) = (q:ℂ)^2 by simp] at he
  rw [he, Complex.ofReal_re]

private theorem t1385_gauss_above (q : ℂ) (n j : ℕ) (h : n < j) :
    ch13Gaussian q n j = 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [ch13Gaussian]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [ch13Gaussian, ih j (by omega), ih (j+1) (by omega), mul_zero, add_zero]

private theorem t1385_gauss_diag (q : ℂ) (n : ℕ) :
    ch13Gaussian q n n = 1 := by
  induction n with
  | zero => simp [ch13Gaussian]
  | succ n ih =>
    rw [ch13Gaussian]
    rw [show ch13Gaussian q n (n+1) = 0 from t1385_gauss_above q n (n+1) (by omega)]
    rw [mul_zero, add_zero, ih]

private theorem t1385_gauss_zero (q : ℂ) (n : ℕ) :
    ch13Gaussian q n 0 = 1 := by
  simp [ch13Gaussian]

/-- The product `∏_{h=j}^{n-1}(1+a q^{2h+1})` is real. -/
private theorem t1385_prod_real (a q : ℝ) (n j : ℕ) :
    (∏ h ∈ Finset.Ico j n, (1 + (a : ℂ) * (q : ℂ) ^ (2*h+1))) =
      ((Finset.prod (Finset.Ico j n) (fun h : ℕ => (1 + a * q ^ (2*h+1))) : ℝ) : ℂ) := by
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro h hh
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]

/-- The finite q-product `(q^2;q^2)_j = ∏_{k=1}^j (1-q^{2k})`. -/
private noncomputable def t1385Q (q : ℝ) (j : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, (1 - q ^ (2*(k+1)))⁻¹

private theorem t1385_Q_nonneg (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    0 ≤ t1385Q q j := by
  unfold t1385Q
  apply Finset.prod_nonneg
  intro k hk
  apply inv_nonneg.mpr
  have hlt : q^(2*(k+1)) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  linarith

/-- `ch13Gaussian (q^2) n j ≤ (q^2;q^2)_j^{-1}`. -/
private theorem t1385_gauss_le_Q (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n j : ℕ) :
    (ch13Gaussian ((q : ℂ)^2) n j).re ≤ t1385Q q j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [t1385Q, t1385_gauss_zero]
    | succ j =>
      rw [t1385_gauss_above ((q:ℂ)^2) 0 (j+1) (by omega)]
      exact t1385_Q_nonneg q hq0 hq1 (j+1)
  | succ n ih =>
    cases j with
    | zero => simp [t1385Q, t1385_gauss_zero]
    | succ j =>
      rw [ch13Gaussian]
      have h1 := ih j
      have h2 := ih (j+1)
      have hcast : (((q:ℂ)^2)^(j+1)) = ((q^(2*(j+1)) : ℝ) : ℂ) := by
        rw [show ((q:ℂ)^2) = ((q^2 : ℝ) : ℂ) by norm_num]
        rw [← Complex.ofReal_pow]
        congr 1
        rw [pow_mul]
      rw [hcast]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero]
      have hQ : t1385Q q (j+1) = t1385Q q j * (1 - q^(2*(j+1)))⁻¹ := by
        unfold t1385Q
        rw [Finset.prod_range_succ]
      have hpos : 0 < 1 - q^(2*(j+1)) := by
        have hlt : q^(2*(j+1)) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
        linarith
      calc
        (ch13Gaussian ((q:ℂ)^2) n j).re + q^(2*(j+1)) * (ch13Gaussian ((q:ℂ)^2) n (j+1)).re
            ≤ t1385Q q j + q^(2*(j+1)) * t1385Q q (j+1) := by
              gcongr
        _ = t1385Q q (j+1) := by
          rw [hQ]
          field_simp [hpos.ne']
          ring

/-- `∏ (1-y_k) ≥ 1 - ∑ y_k` for `y_k ∈ [0,1]`. -/
private theorem t1385_prod_ge (y : ℕ → ℝ) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) (j : ℕ) :
    1 - ∑ k ∈ Finset.range j, y k ≤ ∏ k ∈ Finset.range j, (1 - y k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hyj := hy j
    have h1 : (1 - y j) * (1 - ∑ k ∈ Finset.range j, y k) ≤
        (1 - y j) * ∏ k ∈ Finset.range j, (1 - y k) :=
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hyj.2)
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range j, y k :=
      Finset.sum_nonneg (fun k hk => (hy k).1)
    have h2 : 1 - (∑ k ∈ Finset.range j, y k + y j) ≤
        (1 - y j) * (1 - ∑ k ∈ Finset.range j, y k) := by
      nlinarith [mul_nonneg hsum_nonneg hyj.1]
    linarith

/-- `(q^2;q^2)_j^{-1} < 8/7` for `q < 1/4`. -/
private theorem t1385_Q_lt (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (j : ℕ) :
    t1385Q q j < 8/7 := by
  have hq1' : q < 1 := by linarith
  have hq2_lt : q^2 < 1 := pow_lt_one₀ hq0.le hq1' (by norm_num)
  have hq2_pos : 0 < q^2 := pow_pos hq0 2
  have hprod_ge : 1 - ∑ k ∈ Finset.range j, q^(2*(k+1)) ≤
      ∏ k ∈ Finset.range j, (1 - q^(2*(k+1))) := by
    apply t1385_prod_ge
    intro k
    exact ⟨pow_nonneg hq0.le _, pow_le_one₀ hq0.le hq1'.le⟩
  have hsum_lt : ∑ k ∈ Finset.range j, q^(2*(k+1)) < q^2 / (1 - q^2) := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp; positivity
    · have hgeom : ∑ k ∈ Finset.range j, q^(2*(k+1)) =
          q^2 * (∑ k ∈ Finset.range j, (q^2)^k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [show 2*(k+1) = 2 + 2*k by ring, pow_add]
        ring
      rw [hgeom]
      have hq2ne : q^2 ≠ 1 := ne_of_lt hq2_lt
      have hgeom2 : ∑ k ∈ Finset.range j, (q^2)^k = (1 - (q^2)^j) / (1 - q^2) := by
        have h := geom_sum_mul (q^2) j
        rw [eq_div_iff (sub_ne_zero.mpr hq2ne.symm)]
        linarith [h]
      rw [hgeom2]
      have hpos : 0 < 1 - q^2 := by linarith
      have hq2j : (q^2)^j < 1 := pow_lt_one₀ hq2_pos.le hq2_lt (Nat.ne_of_gt hj)
      rw [show q^2 * ((1 - (q^2)^j) / (1 - q^2)) = (q^2 * (1 - (q^2)^j)) / (1 - q^2) by ring]
      rw [div_lt_iff₀ hpos]
      field_simp [hpos.ne']
      have hq2j' : 0 < 1 - (q^2)^j := by linarith
      have hq2jpos : 0 < (q^2)^j := pow_pos hq2_pos j
      nlinarith [mul_pos hq2_pos hq2j']
  have hprod_pos : 0 < ∏ k ∈ Finset.range j, (1 - q^(2*(k+1))) := by
    apply Finset.prod_pos
    intro k hk
    have : q^(2*(k+1)) < 1 := pow_lt_one₀ hq0.le hq1' (by omega)
    linarith
  have hQeq : t1385Q q j = (∏ k ∈ Finset.range j, (1 - q^(2*(k+1))))⁻¹ := by
    unfold t1385Q
    rw [Finset.prod_inv_distrib]
  rw [hQeq]
  have hprod_gt : 1 - q^2 / (1 - q^2) < ∏ k ∈ Finset.range j, (1 - q^(2*(k+1))) := by
    have h1 : 1 - q^2 / (1 - q^2) < 1 - ∑ k ∈ Finset.range j, q^(2*(k+1)) := by
      linarith
    linarith
  have hbase : 0 < 1 - q^2 / (1 - q^2) := by
    have hpos : 0 < 1 - q^2 := by linarith
    rw [show 1 - q^2 / (1 - q^2) = (1 - 2*q^2)/(1-q^2) by
      field_simp [hpos.ne']; ring]
    exact div_pos (by nlinarith [hq2_pos]) hpos
  have hinv : (∏ k ∈ Finset.range j, (1 - q^(2*(k+1))))⁻¹ <
      (1 - q^2 / (1 - q^2))⁻¹ :=
    (inv_lt_inv₀ hprod_pos hbase).2 hprod_gt
  refine lt_trans hinv ?_
  have hpos : 0 < 1 - q^2 := by linarith
  have hq2lt9 : q^2 < 1/9 := by nlinarith [sq_nonneg q]
  rw [show 1 - q^2 / (1 - q^2) = (1 - 2*q^2)/(1-q^2) by
    field_simp [hpos.ne']; ring]
  rw [inv_div]
  rw [div_lt_iff₀ (by nlinarith [hq2_pos] : 0 < 1 - 2*q^2)]
  nlinarith

/-- `ch13Gaussian (q^2) n j < 8/7` for `q < 1/4`. -/
private theorem t1385_gauss_lt (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (n j : ℕ) :
    (ch13Gaussian ((q : ℂ)^2) n j).re < 8/7 := by
  have hq1' : q < 1 := by linarith
  exact lt_of_le_of_lt (t1385_gauss_le_Q q hq0 hq1' n j) (t1385_Q_lt q hq0 hq1 j)

/-- For `h ≥ 2*i`, the factor `1 + a q^{2h+1}` is positive. -/
private theorem t1385_factor_pos (q a : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (i h : ℕ) (hih : 2*i ≤ h)
    (ha0 : -(q ^ (4 * i + 1))⁻¹ < a) :
    0 < 1 + a * q ^ (2*h+1) := by
  have hqpos : 0 < q^(2*h+1) := pow_pos hq0 _
  have hmul : -(q ^ (4 * i + 1))⁻¹ * q^(2*h+1) < a * q^(2*h+1) :=
    mul_lt_mul_of_pos_right ha0 hqpos
  have hexp : -(q ^ (4 * i + 1))⁻¹ * q^(2*h+1) = -q^(2*(h-2*i)) := by
    have hp : q^(2*h+1) = q^(4*i+1) * q^(2*(h-2*i)) := by
      rw [← pow_add]
      congr 1
      have hsub : 2*(h-2*i) = 2*h - 4*i := by
        rw [Nat.mul_sub_left_distrib]
        ring
      rw [hsub]
      omega
    rw [hp]
    field_simp [hq0.ne']
  rw [hexp] at hmul
  have hle : q^(2*(h-2*i)) ≤ 1 :=
    pow_le_one₀ hq0.le hq1.le
  linarith

/-- For `h < 2*i`, the factor `1 + a q^{2h+1}` is negative. -/
private theorem t1385_factor_neg (q a : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (i h : ℕ) (hih : h < 2*i)
    (ha1 : a < -(q ^ (1 - 4 * (i : ℤ)))) :
    1 + a * q ^ (2*h+1) < 0 := by
  have hi : 1 ≤ i := by omega
  have hqpos : 0 < q^(2*h+1) := pow_pos hq0 _
  have hmul : a * q^(2*h+1) < -(q ^ (1 - 4 * (i : ℤ))) * q^(2*h+1) :=
    mul_lt_mul_of_pos_right ha1 hqpos
  have hqz : q ^ (1 - 4 * (i : ℤ)) = (q^(4*i-1))⁻¹ := by
    have h : (1 - 4 * (i : ℤ)) = -((4*i-1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 4*i)]
      push_cast
      ring
    rw [h, zpow_neg, zpow_natCast]
  rw [hqz] at hmul
  have hexp : -(q^(4*i-1))⁻¹ * q^(2*h+1) = -(q^(4*i-2*h-2))⁻¹ := by
    have hp : q^(2*h+1) = q^(4*i-1) * (q^(4*i-2*h-2))⁻¹ := by
      field_simp [hq0.ne']
      rw [← pow_add]
      congr 1
      have hsub : 4*i-2*h-2 = 4*i - (2*h+2) := by omega
      rw [hsub]
      omega
    rw [hp]
    field_simp [hq0.ne']
  rw [hexp] at hmul
  have hge : 1 ≤ (q^(4*i-2*h-2))⁻¹ := by
    have hqpos' : 0 < q^(4*i-2*h-2) := pow_pos hq0 _
    have hqle : q^(4*i-2*h-2) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    rw [inv_eq_one_div]
    exact (one_le_div hqpos').mpr hqle
  linarith

/-- For `k ≤ 2*i-2`, the factor `1 + a q^{2k+1}` is at most `-15`. -/
private theorem t1385_factor_le_neg15 (q a : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (i k : ℕ) (hi : 1 ≤ i) (hik : k ≤ 2*i-2)
    (ha1 : a < -(q ^ (1 - 4 * (i : ℤ)))) :
    1 + a * q^(2*k+1) ≤ -15 := by
  have hq1' : q < 1 := by linarith
  have hqpos : 0 < q^(2*k+1) := pow_pos hq0 _
  have hmul : a * q^(2*k+1) < -(q ^ (1 - 4 * (i : ℤ))) * q^(2*k+1) :=
    mul_lt_mul_of_pos_right ha1 hqpos
  have hqz : q ^ (1 - 4 * (i : ℤ)) = (q^(4*i-1))⁻¹ := by
    have h : (1 - 4 * (i : ℤ)) = -((4*i-1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 4*i)]
      push_cast
      ring
    rw [h, zpow_neg, zpow_natCast]
  rw [hqz] at hmul
  have hexp : -(q^(4*i-1))⁻¹ * q^(2*k+1) = -(q^(4*i-2*k-2))⁻¹ := by
    have hp : q^(2*k+1) = q^(4*i-1) * (q^(4*i-2*k-2))⁻¹ := by
      field_simp [hq0.ne']
      rw [← pow_add]
      congr 1
      have hsub : 4*i-2*k-2 = 4*i - (2*k+2) := by omega
      rw [hsub]
      omega
    rw [hp]
    field_simp [hq0.ne']
  rw [hexp] at hmul
  have hge : 16 ≤ (q^(4*i-2*k-2))⁻¹ := by
    have hqpos' : 0 < q^(4*i-2*k-2) := pow_pos hq0 _
    have hqle : q^(4*i-2*k-2) ≤ 1/16 := by
      have h1 : q^(4*i-2*k-2) ≤ q^2 := pow_le_pow_of_le_one hq0.le hq1'.le (by omega)
      have h2 : q^2 ≤ 1/16 := by nlinarith [hq0, hq1]
      linarith
    rw [inv_eq_one_div]
    rw [le_div_iff₀ hqpos']
    nlinarith
  linarith

theorem theorem_13_8_5 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n i : ℕ) (hi : 2 * i ≤ n) (a : ℝ)
    (ha0 : -(q ^ (4 * i + 1))⁻¹ < a)
    (ha1 : a < -(q ^ (1 - 4 * (i : ℤ)))) :
    0 < (ch13PBar (q : ℂ) n (a : ℂ)).re := by
  have hq1' : q < 1 := by linarith
  have hq2 : |q^2| < 1 := by
    rw [abs_pow, abs_of_pos hq0]
    exact pow_lt_one₀ hq0.le hq1' (by norm_num)
  have hpref : 0 < (qPochInf ((q:ℂ)^2) ((q:ℂ)^2)).re := by
    rw [t1385_cast_pow q 2 2 hq2, Complex.ofReal_re]
    exact qPochR_pos (q^2) (q^2) hq2 hq2
  have hcast : qPochInf ((q:ℂ)^2) ((q:ℂ)^2) =
      ((qPochInf ((q:ℂ)^2) ((q:ℂ)^2)).re : ℂ) := by
    rw [t1385_cast_pow q 2 2 hq2, Complex.ofReal_re]
  let S : ℝ := ∑ j ∈ Finset.range (n+1),
      (ch13Gaussian ((q:ℂ)^2) n j).re *
        (∏ h ∈ Finset.Ico j n, (1 + (a:ℂ)*(q:ℂ)^(2*h+1))).re
  have hsum_real : (∑ j ∈ Finset.range (n+1),
      ch13Gaussian ((q:ℂ)^2) n j *
        ∏ h ∈ Finset.Ico j n, (1 + (a:ℂ)*(q:ℂ)^(2*h+1))) = (S : ℂ) := by
    rw [show (S : ℂ) = ((∑ j ∈ Finset.range (n+1),
        (ch13Gaussian ((q:ℂ)^2) n j).re *
          (∏ h ∈ Finset.Ico j n, (1 + (a:ℂ)*(q:ℂ)^(2*h+1))).re : ℝ) : ℂ) by rfl]
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [t1385_gauss_real q hq0.le n j,
      t1385_prod_real a q n j, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
  have hS : 0 < S := by
    by_cases hi0 : i = 0
    · subst hi0
      have hS_eq : S = ∑ j ∈ Finset.range (n+1), (ch13Gaussian ((q:ℂ)^2) n j).re *
          (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1))) := by
        unfold S
        apply Finset.sum_congr rfl
        intro j hj
        rw [t1385_prod_real a q n j, Complex.ofReal_re]
      rw [hS_eq]
      have hf (j : ℕ) : 0 ≤ (ch13Gaussian ((q:ℂ)^2) n j).re *
          (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1))) := by
        apply mul_nonneg (t1385_gauss_re_nonneg q hq0.le n j)
        apply Finset.prod_nonneg
        intro h hh
        have hfac : 0 < 1 + a*q^(2*h+1) := by
          have haq : -1 < a*q := by
            have hmul : -(q^1)⁻¹ * q < a * q := mul_lt_mul_of_pos_right ha0 hq0
            have h : -(q^1)⁻¹ * q = -1 := by field_simp [hq0.ne']
            linarith
          have hqle : q^(2*h+1) ≤ q := by
            rw [show 2*h+1 = 1 + 2*h by omega, pow_add]
            have hq2h : q^(2*h) ≤ 1 := pow_le_one₀ hq0.le hq1'.le
            calc q^1 * q^(2*h) ≤ q^1 * 1 :=
                  mul_le_mul_of_nonneg_left hq2h (pow_nonneg hq0.le 1)
              _ = q := by ring
          have ha1' : a < -q := by simpa using ha1
          have haneg : a < 0 := by linarith
          have hmul2 : a*q ≤ a*q^(2*h+1) := mul_le_mul_of_nonpos_left hqle haneg.le
          linarith
        linarith
      have hfn : (ch13Gaussian ((q:ℂ)^2) n n).re *
          (∏ h ∈ Finset.Ico n n, (1 + a*q^(2*h+1))) = 1 := by
        rw [t1385_gauss_diag]
        simp
      have hle : (ch13Gaussian ((q:ℂ)^2) n n).re *
          (∏ h ∈ Finset.Ico n n, (1 + a*q^(2*h+1))) ≤
          ∑ j ∈ Finset.range (n+1), (ch13Gaussian ((q:ℂ)^2) n j).re *
            (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1))) :=
        Finset.single_le_sum (fun j hj => hf j) (Finset.mem_range.mpr (by omega))
      rw [hfn] at hle
      linarith
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      let Q : ℝ := ∏ h ∈ Finset.Ico (2*i) n, (1 + a*q^(2*h+1))
      let T : ℝ := (∏ h ∈ Finset.Ico 0 (2*i-1), (1 + a*q^(2*h+1))) +
          ∑ j ∈ Finset.Ico 1 (2*i), (ch13Gaussian ((q:ℂ)^2) n j).re *
            (∏ h ∈ Finset.Ico j (2*i-1), (1 + a*q^(2*h+1)))
      let R : ℝ := ∑ j ∈ Finset.Ico (2*i) (n+1), (ch13Gaussian ((q:ℂ)^2) n j).re *
            (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1)))
      have hkey : S = (1 + a*q^(4*i-1)) * Q * T + R := by
        have hS_eq : S = ∑ j ∈ Finset.range (n+1), (ch13Gaussian ((q:ℂ)^2) n j).re *
            (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1))) := by
          unfold S
          apply Finset.sum_congr rfl
          intro j hj
          rw [t1385_prod_real a q n j, Complex.ofReal_re]
        rw [hS_eq]
        have hsplit : ∑ j ∈ Finset.range (n+1), (ch13Gaussian ((q:ℂ)^2) n j).re *
              (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1))) =
            (∑ j ∈ Finset.Ico 0 (2*i), (ch13Gaussian ((q:ℂ)^2) n j).re *
              (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1)))) +
            (∑ j ∈ Finset.Ico (2*i) (n+1), (ch13Gaussian ((q:ℂ)^2) n j).re *
              (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1)))) := by
          rw [Finset.range_eq_Ico]
          rw [← Finset.sum_Ico_consecutive (fun j : ℕ => (ch13Gaussian ((q:ℂ)^2) n j).re *
              (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1)))) (by omega : 0 ≤ 2*i) (by omega : 2*i ≤ n+1)]
        rw [hsplit]
        have hR_eq : R = ∑ j ∈ Finset.Ico (2*i) (n+1), (ch13Gaussian ((q:ℂ)^2) n j).re *
              (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1))) := rfl
        rw [hR_eq]
        have hPdecomp (j : ℕ) (hj : j ∈ Finset.Ico 0 (2*i)) :
            (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1))) =
              (∏ h ∈ Finset.Ico j (2*i-1), (1 + a*q^(2*h+1))) * (1 + a*q^(4*i-1)) * Q := by
          have hj' : j ≤ 2*i-1 := by
            have := (Finset.mem_Ico.mp hj).2
            omega
          have h2 : 2*i-1 ≤ n := by omega
          rw [← Finset.prod_Ico_consecutive (fun h : ℕ => (1 + a*q^(2*h+1))) hj' h2]
          have hinner : (∏ h ∈ Finset.Ico (2*i-1) n, (1 + a*q^(2*h+1))) =
              (1 + a*q^(4*i-1)) * Q := by
            rw [← Finset.prod_Ico_consecutive (fun h : ℕ => (1 + a*q^(2*h+1))) (by omega : 2*i-1 ≤ 2*i) (by omega : 2*i ≤ n)]
            have hsingle : Finset.Ico (2*i-1) (2*i) = {2*i-1} := by
              ext h; simp [Finset.mem_Ico]; omega
            rw [hsingle]
            simp only [Finset.prod_singleton]
            rw [show 2*(2*i-1)+1 = 4*i-1 by omega]
          rw [hinner]
          ring
        have hfirst : ∑ j ∈ Finset.Ico 0 (2*i), (ch13Gaussian ((q:ℂ)^2) n j).re *
              (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1))) =
            (1 + a*q^(4*i-1)) * Q * T := by
          have hsum : ∑ j ∈ Finset.Ico 0 (2*i), (ch13Gaussian ((q:ℂ)^2) n j).re *
                (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1))) =
              (1 + a*q^(4*i-1)) * Q *
                ∑ j ∈ Finset.Ico 0 (2*i), (ch13Gaussian ((q:ℂ)^2) n j).re *
                  (∏ h ∈ Finset.Ico j (2*i-1), (1 + a*q^(2*h+1))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            rw [hPdecomp j hj]
            ring
          rw [hsum]
          have hsumT : ∑ j ∈ Finset.Ico 0 (2*i), (ch13Gaussian ((q:ℂ)^2) n j).re *
                (∏ h ∈ Finset.Ico j (2*i-1), (1 + a*q^(2*h+1))) = T := by
            unfold T
            rw [← Finset.sum_Ico_consecutive (fun j : ℕ => (ch13Gaussian ((q:ℂ)^2) n j).re *
                (∏ h ∈ Finset.Ico j (2*i-1), (1 + a*q^(2*h+1)))) (by omega : 0 ≤ 1) (by omega : 1 ≤ 2*i)]
            simp [t1385_gauss_zero]
          rw [hsumT]
        rw [hfirst]
      have hQ : 0 < Q := by
        unfold Q
        apply Finset.prod_pos
        intro h hh
        exact t1385_factor_pos q a hq0 hq1' i h (by
          have := (Finset.mem_Ico.mp hh).1
          omega) ha0
      have hR : 0 < R := by
        unfold R
        have hf (j : ℕ) (hj : j ∈ Finset.Ico (2*i) (n+1)) :
            0 ≤ (ch13Gaussian ((q:ℂ)^2) n j).re *
              (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1))) := by
          apply mul_nonneg (t1385_gauss_re_nonneg q hq0.le n j)
          apply Finset.prod_nonneg
          intro h hh
          have hj2i : 2*i ≤ j := (Finset.mem_Ico.mp hj).1
          have hjh : j ≤ h := (Finset.mem_Ico.mp hh).1
          exact le_of_lt (t1385_factor_pos q a hq0 hq1' i h (by omega) ha0)
        have hfn : (ch13Gaussian ((q:ℂ)^2) n n).re *
            (∏ h ∈ Finset.Ico n n, (1 + a*q^(2*h+1))) = 1 := by
          rw [t1385_gauss_diag]
          simp
        have hle : (ch13Gaussian ((q:ℂ)^2) n n).re *
            (∏ h ∈ Finset.Ico n n, (1 + a*q^(2*h+1))) ≤
            ∑ j ∈ Finset.Ico (2*i) (n+1), (ch13Gaussian ((q:ℂ)^2) n j).re *
              (∏ h ∈ Finset.Ico j n, (1 + a*q^(2*h+1))) :=
          Finset.single_le_sum (fun j hj => hf j hj) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        rw [hfn] at hle
        linarith
      have hT : T < 0 := by
        let c : ℕ → ℝ := fun h => 1 + a*q^(2*h+1)
        let g : ℕ → ℝ := fun j => (ch13Gaussian ((q:ℂ)^2) n j).re
        let U : ℕ → ℝ := fun k => ∑ j ∈ Finset.Ico 0 (k+1), g j * ∏ h ∈ Finset.Ico j k, c h
        have hU_zero : U 0 = 1 := by
          unfold U
          simp [g, t1385_gauss_zero]
        have hU_rec : ∀ k, U (k+1) = U k * c k + g (k+1) := by
          intro k
          unfold U
          rw [Finset.sum_Ico_succ_top (by omega : 0 ≤ k+1)]
          have h1 : (∑ j ∈ Finset.Ico 0 (k+1), g j * ∏ h ∈ Finset.Ico j (k+1), c h) =
              (∑ j ∈ Finset.Ico 0 (k+1), g j * ∏ h ∈ Finset.Ico j k, c h) * c k := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.prod_Ico_succ_top (by have := (Finset.mem_Ico.mp hj).2; omega)]
            ring
          rw [h1]
          simp
        have hT_eq : T = U (2*i-1) := by
          unfold T U
          simp only [c, g]
          have h2i : 2*i-1+1 = 2*i := by omega
          rw [h2i]
          rw [← Finset.sum_Ico_consecutive (fun j => (ch13Gaussian ((q:ℂ)^2) n j).re *
              ∏ h ∈ Finset.Ico j (2*i-1), (1 + a*q^(2*h+1))) (by omega : 0 ≤ 1) (by omega : 1 ≤ 2*i)]
          have h01 : Finset.Ico 0 1 = ({0} : Finset ℕ) := by
            ext x; simp [Finset.mem_Ico]
          rw [h01, Finset.sum_singleton, t1385_gauss_zero, Complex.one_re, one_mul]
        have hc_bound : ∀ k, k ≤ 2*i-2 → c k ≤ -15 := by
          intro k hk
          exact t1385_factor_le_neg15 q a hq0 hq1 i k hi_pos hk ha1
        have hg_nonneg : ∀ j, 0 ≤ g j := by
          intro j; exact t1385_gauss_re_nonneg q hq0.le n j
        have hg_lt : ∀ j, g j < 8/7 := by
          intro j; exact t1385_gauss_lt q hq0 hq1 n j
        have hU_ind : ∀ k ≤ 2*i-1, (1:ℝ) ≤ (-1:ℝ)^k * U k := by
          intro k hk
          induction k with
          | zero =>
            rw [hU_zero]
            norm_num
          | succ k ih =>
            have hk' : k ≤ 2*i-1 := by omega
            have ih' := ih hk'
            have hk2 : k ≤ 2*i-2 := by omega
            have hc := hc_bound k hk2
            have hg0 := hg_nonneg (k+1)
            have hgl := hg_lt (k+1)
            rw [hU_rec k]
            have hstep : (-1:ℝ)^(k+1) * (U k * c k + g (k+1)) =
                ((-1:ℝ)^k * U k) * (-c k) + (-1:ℝ)^(k+1) * g (k+1) := by
              ring
            rw [hstep]
            have h1 : (15:ℝ) ≤ ((-1:ℝ)^k * U k) * (-c k) := by
              have hA : (1:ℝ) ≤ (-1)^k * U k := ih'
              have hB : (15:ℝ) ≤ -c k := by linarith
              have hA0 : (0:ℝ) ≤ (-1)^k * U k := by linarith
              have h := mul_le_mul hA hB (by norm_num : (0:ℝ) ≤ 15) hA0
              simpa using h
            have hpm : (-1:ℝ) ≤ (-1:ℝ)^(k+1) := by
              rcases neg_one_pow_eq_or ℝ (k+1) with h | h <;> rw [h] <;> norm_num
            have h2 : -g (k+1) ≤ (-1:ℝ)^(k+1) * g (k+1) := by
              have := mul_le_mul_of_nonneg_right hpm hg0
              simpa using this
            linarith
        have hfin := hU_ind (2*i-1) (by omega)
        have hodd : (-1:ℝ)^(2*i-1) = -1 := by
          have h : 2*i-1 = 2*(i-1)+1 := by omega
          rw [h, pow_succ, pow_mul]
          norm_num
        rw [hodd] at hfin
        rw [hT_eq]
        linarith
      have hfac : 1 + a*q^(4*i-1) < 0 := by
        have h := t1385_factor_neg q a hq0 hq1' i (2*i-1) (by omega) ha1
        have hexp : 2*(2*i-1)+1 = 4*i-1 := by omega
        rwa [hexp] at h
      rw [hkey]
      have h1 : 0 < (1 + a*q^(4*i-1)) * Q * T := by
        have h2 : (1 + a*q^(4*i-1)) * Q < 0 := mul_neg_of_neg_of_pos hfac hQ
        exact mul_pos_of_neg_of_neg h2 hT
      linarith
  unfold ch13PBar
  rw [hcast, hsum_real, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos hpref hS

end RamanujanLostNotebook.PartI


