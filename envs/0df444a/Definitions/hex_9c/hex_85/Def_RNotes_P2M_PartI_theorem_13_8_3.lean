-- Prove2me | Definitions.hex_9c.hex_85.Def_RNotes_P2M_PartI_theorem_13_8_3
-- name    : RNotes_P2M_PartI_theorem_13_8_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:35:02.028364+00:00
-- url     : https://prove2.me/theorems/9c850e12-585d-542e-bd34-7075bd29d5ca
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_8_3
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_8_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 18 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_8_3 of the rnote repository at d8d674d3.

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ce.hex_87.Def_RNotes_PartI_Chapter03_Entry_3_2_15
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_8_3`

Title: Negative grid values in the printed strict range.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.8.3, p. 298.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (qPochR qPochR_multipliable qPochR_pos)

/-- `HasProd` for the complexified real q-product. -/
private theorem t1383_hasProd (a b : ℝ) (hb : |b| < 1) :
    HasProd (fun n : ℕ => 1 - (a : ℂ) * (b : ℂ) ^ n) (qPochR a b : ℂ) := by
  have h : HasProd (fun n : ℕ => 1 - a * b ^ n) (qPochR a b) :=
    (qPochR_multipliable a b hb).hasProd
  have hc := h.map Complex.ofRealHom Complex.continuous_ofReal
  first
  | simpa only [Function.comp_def, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow] using hc
  | simpa [Function.comp_def] using hc

private theorem t1383_cast (a b : ℝ) (hb : |b| < 1) :
    qPochInf (a : ℂ) (b : ℂ) = (qPochR a b : ℂ) :=
  (t1383_hasProd a b hb).tprod_eq

private theorem t1383_cast_pow (q : ℝ) (m n : ℕ) (hn : |q ^ n| < 1) :
    qPochInf ((q : ℂ) ^ m) ((q : ℂ) ^ n) =
      (qPochR (q ^ m) (q ^ n) : ℂ) := by
  have hc := t1383_cast (q ^ m) (q ^ n) hn
  simp only [Complex.ofReal_pow] at hc
  exact hc

/-- The Gaussian polynomial is a nonnegative real. -/
private theorem t1383_gauss (q : ℝ) (hq : 0 ≤ q) (n j : ℕ) :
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

private theorem t1383_gauss_re_nonneg (q : ℝ) (hq : 0 ≤ q) (n j : ℕ) :
    0 ≤ (ch13Gaussian ((q : ℂ)^2) n j).re := by
  obtain ⟨r, hr, he⟩ := t1383_gauss (q^2) (sq_nonneg q) n j
  rw [show ((q^2:ℝ):ℂ) = (q:ℂ)^2 by simp] at he
  rw [he, Complex.ofReal_re]
  exact hr

private theorem t1383_gauss_real (q : ℝ) (hq : 0 ≤ q) (n j : ℕ) :
    ch13Gaussian ((q : ℂ)^2) n j = ((ch13Gaussian ((q : ℂ)^2) n j).re : ℂ) := by
  obtain ⟨r, hr, he⟩ := t1383_gauss (q^2) (sq_nonneg q) n j
  rw [show ((q^2:ℝ):ℂ) = (q:ℂ)^2 by simp] at he
  rw [he, Complex.ofReal_re]

private theorem t1383_gauss_above (q : ℂ) (n j : ℕ) (h : n < j) :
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

private theorem t1383_gauss_diag (q : ℂ) (n : ℕ) :
    ch13Gaussian q n n = 1 := by
  induction n with
  | zero => simp [ch13Gaussian]
  | succ n ih =>
    rw [ch13Gaussian]
    rw [show ch13Gaussian q n (n+1) = 0 from t1383_gauss_above q n (n+1) (by omega)]
    rw [mul_zero, add_zero, ih]

private theorem t1383_gauss_zero (q : ℂ) (n : ℕ) :
    ch13Gaussian q n 0 = 1 := by
  simp [ch13Gaussian]

/-- The product `∏_{h=j}^{n-1}(1+a q^{2h+1})` is real. -/
private theorem t1383_prod_real (a q : ℝ) (n j : ℕ) :
    (∏ h ∈ Finset.Ico j n, (1 + (a : ℂ) * (q : ℂ) ^ (2*h+1))) =
      ((Finset.prod (Finset.Ico j n) (fun h : ℕ => (1 + a * q ^ (2*h+1))) : ℝ) : ℂ) := by
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro h hh
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]

/-- The finite q-product `(q^2;q^2)_j = ∏_{k=1}^j (1-q^{2k})`. -/
private noncomputable def t1383Q (q : ℝ) (j : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, (1 - q ^ (2*(k+1)))⁻¹

private theorem t1383_Q_nonneg (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    0 ≤ t1383Q q j := by
  unfold t1383Q
  apply Finset.prod_nonneg
  intro k hk
  apply inv_nonneg.mpr
  have hlt : q^(2*(k+1)) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  linarith

/-- `ch13Gaussian (q^2) n j ≤ (q^2;q^2)_j^{-1}`. -/
private theorem t1383_gauss_le_Q (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n j : ℕ) :
    (ch13Gaussian ((q : ℂ)^2) n j).re ≤ t1383Q q j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [t1383Q, t1383_gauss_zero]
    | succ j =>
      rw [t1383_gauss_above ((q:ℂ)^2) 0 (j+1) (by omega)]
      exact t1383_Q_nonneg q hq0 hq1 (j+1)
  | succ n ih =>
    cases j with
    | zero => simp [t1383Q, t1383_gauss_zero]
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
      have hQ : t1383Q q (j+1) = t1383Q q j * (1 - q^(2*(j+1)))⁻¹ := by
        unfold t1383Q
        rw [Finset.prod_range_succ]
      have hpos : 0 < 1 - q^(2*(j+1)) := by
        have hlt : q^(2*(j+1)) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
        linarith
      calc
        (ch13Gaussian ((q:ℂ)^2) n j).re + q^(2*(j+1)) * (ch13Gaussian ((q:ℂ)^2) n (j+1)).re
            ≤ t1383Q q j + q^(2*(j+1)) * t1383Q q (j+1) := by
              gcongr
        _ = t1383Q q (j+1) := by
          rw [hQ]
          field_simp [hpos.ne']
          ring

/-- `∏ (1-y_k) ≥ 1 - ∑ y_k` for `y_k ∈ [0,1]`. -/
private theorem t1383_prod_ge (y : ℕ → ℝ) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) (j : ℕ) :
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
private theorem t1383_Q_lt (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (j : ℕ) :
    t1383Q q j < 8/7 := by
  have hq1' : q < 1 := by linarith
  have hq2_lt : q^2 < 1 := pow_lt_one₀ hq0.le hq1' (by norm_num)
  have hq2_pos : 0 < q^2 := pow_pos hq0 2
  have hprod_ge : 1 - ∑ k ∈ Finset.range j, q^(2*(k+1)) ≤
      ∏ k ∈ Finset.range j, (1 - q^(2*(k+1))) := by
    apply t1383_prod_ge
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
  have hQeq : t1383Q q j = (∏ k ∈ Finset.range j, (1 - q^(2*(k+1))))⁻¹ := by
    unfold t1383Q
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
private theorem t1383_gauss_lt (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (n j : ℕ) :
    (ch13Gaussian ((q : ℂ)^2) n j).re < 8/7 := by
  have hq1' : q < 1 := by linarith
  exact lt_of_le_of_lt (t1383_gauss_le_Q q hq0 hq1' n j) (t1383_Q_lt q hq0 hq1 j)

/-- The stronger grid statement: `2m+1 ≤ n`. -/
theorem ch13P_even_grid_neg (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (m n : ℕ) (hm : 2 * m + 1 ≤ n) :
    (ch13P (q : ℂ) n ((-(q ^ (4 * m + 2))⁻¹ : ℝ) : ℂ)).re < 0 := by
  have hq1' : q < 1 := by linarith
  have hq2 : |q^2| < 1 := by
    rw [abs_pow, abs_of_pos hq0]
    exact pow_lt_one₀ hq0.le hq1' (by norm_num)
  have hpref : 0 < qPochR (q^2) (q^2) := qPochR_pos (q^2) (q^2) hq2 hq2
  have hcast : qPochInf ((q:ℂ)^2) ((q:ℂ)^2) =
      ((qPochInf ((q:ℂ)^2) ((q:ℂ)^2)).re : ℂ) := by
    rw [t1383_cast_pow q 2 2 hq2, Complex.ofReal_re]
  let a : ℝ := -(q^(4*m+2))⁻¹
  let c : ℕ → ℝ := fun h => 1 + a*q^(2*h+1)
  let g : ℕ → ℝ := fun j => (ch13Gaussian ((q:ℂ)^2) n j).re
  let w : ℕ → ℝ := fun j => g j * q^(2*j)
  let S : ℝ := ∑ j ∈ Finset.range (n+1), w j * ∏ h ∈ Finset.Ico j n, c h
  let Q : ℝ := ∏ h ∈ Finset.Ico (2*m+1) n, c h
  let U : ℕ → ℝ := fun k => ∑ j ∈ Finset.Ico 0 (k+1), w j * ∏ h ∈ Finset.Ico j k, c h
  let T : ℝ := U (2*m+1)
  let R : ℝ := ∑ j ∈ Finset.Ico (2*m+2) (n+1), w j * ∏ h ∈ Finset.Ico j n, c h
  have hsum_real : (∑ j ∈ Finset.range (n+1),
      ch13Gaussian ((q : ℂ)^2) n j * (q : ℂ)^(2*j) *
        ∏ h ∈ Finset.Ico j n, (1+(a : ℂ)*(q : ℂ)^(2*h+1))) =
      ((∑ j ∈ Finset.range (n+1), w j * ∏ h ∈ Finset.Ico j n, c h : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [w, g, c, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
      Complex.ofReal_add, Complex.ofReal_one]
    rw [← t1383_gauss_real q hq0.le n j]
  -- The factors `c h` are at most `-3` for `h ≤ 2m`.
  have hc_neg3 : ∀ h, h ≤ 2*m → c h ≤ -3 := by
    intro h hh
    have hqpos : 0 < q^(2*h+1) := pow_pos hq0 _
    have hfac : a * q^(2*h+1) = -(q^(4*m+1-2*h))⁻¹ := by
      dsimp [a]
      rw [neg_mul]
      congr 1
      have hp : q^(2*h+1) = q^(4*m+2) * (q^(4*m+1-2*h))⁻¹ := by
        field_simp [hq0.ne']
        rw [← pow_add]
        congr 1
        omega
      rw [hp]
      field_simp [hq0.ne']
    have hqle : q^(4*m+1-2*h) ≤ 1/4 := by
      have h1 : q^(4*m+1-2*h) ≤ q^1 := pow_le_pow_of_le_one hq0.le hq1'.le (by omega)
      have h2 : q^1 ≤ 1/4 := by simpa using hq1.le
      linarith
    have hqpos' : 0 < q^(4*m+1-2*h) := pow_pos hq0 _
    have hinv : 4 ≤ (q^(4*m+1-2*h))⁻¹ := by
      rw [inv_eq_one_div]
      rw [le_div_iff₀ hqpos']
      nlinarith
    dsimp [c]
    rw [hfac]
    linarith
  -- The factors `c h` are in `(0,1]` for `h ≥ 2m+1`.
  have hc_pos : ∀ h, 2*m+1 ≤ h → 0 < c h ∧ c h ≤ 1 := by
    intro h hh
    have hfac : a * q^(2*h+1) = -q^(2*(h-(2*m+1))+1) := by
      dsimp [a]
      rw [neg_mul]
      congr 1
      have hp : q^(2*h+1) = q^(4*m+2) * q^(2*(h-(2*m+1))+1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hp]
      field_simp [hq0.ne']
    have hqpos : 0 < q^(2*(h-(2*m+1))+1) := pow_pos hq0 _
    have hqlt : q^(2*(h-(2*m+1))+1) < 1 :=
      pow_lt_one₀ hq0.le hq1' (by omega)
    dsimp [c]
    rw [hfac]
    constructor <;> linarith
  -- The weight `w j` is nonnegative and bounded by `(8/7) q^(2j)`.
  have hw_nonneg : ∀ j, 0 ≤ w j := by
    intro j
    dsimp [w, g]
    exact mul_nonneg (t1383_gauss_re_nonneg q hq0.le n j) (pow_nonneg hq0.le _)
  have hw_le : ∀ j, w j ≤ (8/7) * q^(2*j) := by
    intro j
    dsimp [w, g]
    have hg := t1383_gauss_lt q hq0 hq1 n j
    have hqpow : q^(2*j) ≤ 1 := pow_le_one₀ hq0.le hq1'.le
    have hqpow_nonneg : 0 ≤ q^(2*j) := pow_nonneg hq0.le _
    nlinarith [hg, hqpow, hqpow_nonneg]
  -- The product `Q` is positive and at least `2/3`.
  have hQ_pos : 0 < Q := by
    dsimp [Q]
    apply Finset.prod_pos
    intro h hh
    exact (hc_pos h (Finset.mem_Ico.mp hh).1).1
  have hQ_ge : (2:ℝ)/3 ≤ Q := by
    dsimp [Q]
    rw [Finset.prod_Ico_eq_prod_range]
    have hprod : (∏ x ∈ Finset.range (n - (2*m+1)),
        c (2*m+1+x)) = ∏ x ∈ Finset.range (n - (2*m+1)), (1 - q^(2*x+1)) := by
      apply Finset.prod_congr rfl
      intro x hx
      have hfac : a * q^(2*(2*m+1+x)+1) = -q^(2*x+1) := by
        dsimp [a]
        rw [neg_mul]
        congr 1
        have hp : q^(2*(2*m+1+x)+1) = q^(4*m+2) * q^(2*x+1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hp]
        field_simp [hq0.ne']
      dsimp [c]
      rw [hfac]
      ring
    rw [hprod]
    have hprod_ge := t1383_prod_ge (fun x => q^(2*x+1))
      (fun x => ⟨pow_nonneg hq0.le _, pow_le_one₀ hq0.le hq1'.le⟩) (n - (2*m+1))
    have hsum_lt : ∑ x ∈ Finset.range (n - (2*m+1)), q^(2*x+1) < 1/3 := by
      rcases Nat.eq_zero_or_pos (n - (2*m+1)) with hzero | hposn
      · rw [hzero]; simp
      · have hgeom : ∑ x ∈ Finset.range (n - (2*m+1)), q^(2*x+1) =
            q * (∑ x ∈ Finset.range (n - (2*m+1)), (q^2)^x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [show 2*x+1 = 1 + 2*x by ring, pow_add]
          ring
        rw [hgeom]
        have hq2_lt : q^2 < 1 := pow_lt_one₀ hq0.le hq1' (by norm_num)
        have hq2_pos : 0 < q^2 := pow_pos hq0 2
        have hq2ne : q^2 ≠ 1 := ne_of_lt hq2_lt
        have hgeom2 : ∑ x ∈ Finset.range (n - (2*m+1)), (q^2)^x =
            (1 - (q^2)^(n - (2*m+1))) / (1 - q^2) := by
          have h := geom_sum_mul (q^2) (n - (2*m+1))
          rw [eq_div_iff (sub_ne_zero.mpr hq2ne.symm)]
          linarith [h]
        rw [hgeom2]
        have hpos : 0 < 1 - q^2 := by linarith
        have hq2n : (q^2)^(n - (2*m+1)) < 1 :=
          pow_lt_one₀ hq2_pos.le hq2_lt (Nat.ne_of_gt hposn)
        rw [show q * ((1 - (q^2)^(n - (2*m+1))) / (1 - q^2)) =
            (q * (1 - (q^2)^(n - (2*m+1)))) / (1 - q^2) by ring]
        rw [div_lt_iff₀ hpos]
        have hq2n_le : (q^2)^(n - (2*m+1)) ≤ 1 := pow_le_one₀ hq2_pos.le hq2_lt.le
        have h1 : q * (1 - (q^2)^(n - (2*m+1))) < 1/4 := by
          have hle : 1 - (q^2)^(n - (2*m+1)) ≤ 1 := by
            linarith [pow_nonneg hq2_pos.le (n - (2*m+1))]
          have h2 : q * (1 - (q^2)^(n - (2*m+1))) ≤ q :=
            mul_le_of_le_one_right hq0.le hle
          linarith
        have h2 : (1:ℝ)/4 ≤ 1/3 * (1 - q^2) := by
          have hq2_le : q^2 ≤ 1/16 := by nlinarith [hq0, hq1]
          nlinarith
        linarith
    linarith
  -- The Horner recursion `U`.
  have hU_zero : U 0 = 1 := by
    dsimp [U, w, g]
    simp [t1383_gauss_zero]
  have hU_rec : ∀ k, U (k+1) = U k * c k + w (k+1) := by
    intro k
    dsimp [U]
    rw [Finset.sum_Ico_succ_top (by omega : 0 ≤ k+1)]
    have h1 : (∑ j ∈ Finset.Ico 0 (k+1), w j * ∏ h ∈ Finset.Ico j (k+1), c h) =
        (∑ j ∈ Finset.Ico 0 (k+1), w j * ∏ h ∈ Finset.Ico j k, c h) * c k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.prod_Ico_succ_top (by have := (Finset.mem_Ico.mp hj).2; omega)]
      ring
    rw [h1]
    simp
  have hU_ind : ∀ k ≤ 2*m+1, (1:ℝ) ≤ (-1:ℝ)^k * U k := by
    intro k hk
    induction k with
    | zero =>
      rw [hU_zero]
      norm_num
    | succ k ih =>
      have hk' : k ≤ 2*m+1 := by omega
      have ih' := ih hk'
      have hk2 : k ≤ 2*m := by omega
      have hc := hc_neg3 k hk2
      have hw0 := hw_nonneg (k+1)
      have hwl := hw_le (k+1)
      rw [hU_rec k]
      have hstep : (-1:ℝ)^(k+1) * (U k * c k + w (k+1)) =
          ((-1:ℝ)^k * U k) * (-c k) + (-1:ℝ)^(k+1) * w (k+1) := by
        ring
      rw [hstep]
      have h1 : (3:ℝ) ≤ ((-1:ℝ)^k * U k) * (-c k) := by
        have hA : (1:ℝ) ≤ (-1)^k * U k := ih'
        have hB : (3:ℝ) ≤ -c k := by linarith
        have hA0 : (0:ℝ) ≤ (-1)^k * U k := by linarith
        have h := mul_le_mul hA hB (by norm_num : (0:ℝ) ≤ 3) hA0
        simpa using h
      have hpm : (-1:ℝ) ≤ (-1:ℝ)^(k+1) := by
        rcases neg_one_pow_eq_or ℝ (k+1) with h | h <;> rw [h] <;> norm_num
      have h2 : -w (k+1) ≤ (-1:ℝ)^(k+1) * w (k+1) := by
        have := mul_le_mul_of_nonneg_right hpm hw0
        simpa using this
      have h3 : (8/7:ℝ) ≥ w (k+1) := by
        have hqpow : q^(2*(k+1)) ≤ 1 := pow_le_one₀ hq0.le hq1'.le
        nlinarith [hwl, hqpow, pow_nonneg hq0.le (2*(k+1))]
      linarith
  have hT_le : T ≤ -1 := by
    have hfin := hU_ind (2*m+1) (by omega)
    have hodd : (-1:ℝ)^(2*m+1) = -1 := by
      have h : 2*m+1 = 2*m+1 := rfl
      rw [show 2*m+1 = 2*m + 1 by rfl, pow_succ, pow_mul]
      norm_num
    rw [hodd] at hfin
    dsimp [T]
    linarith
  -- The tail `R` is bounded by `8/105`.
  have hR_le : R ≤ 8/105 := by
    dsimp [R]
    have hterm : ∀ j ∈ Finset.Ico (2*m+2) (n+1),
        w j * ∏ h ∈ Finset.Ico j n, c h ≤ (8/7) * q^(2*j) := by
      intro j hj
      have hj2 : 2*m+1 ≤ j := by
        have := (Finset.mem_Ico.mp hj).1
        omega
      have hprod_nonneg : 0 ≤ ∏ h ∈ Finset.Ico j n, c h := by
        apply Finset.prod_nonneg
        intro h hh
        exact (hc_pos h (by
          have := (Finset.mem_Ico.mp hh).1
          omega)).1.le
      have hprod_le_one : ∏ h ∈ Finset.Ico j n, c h ≤ 1 := by
        apply Finset.prod_le_one
        · intro h hh
          exact (hc_pos h (by
            have := (Finset.mem_Ico.mp hh).1
            omega)).1.le
        · intro h hh
          exact (hc_pos h (by
            have := (Finset.mem_Ico.mp hh).1
            omega)).2
      calc
        w j * ∏ h ∈ Finset.Ico j n, c h ≤ w j * 1 :=
          mul_le_mul_of_nonneg_left hprod_le_one (hw_nonneg j)
        _ = w j := mul_one _
        _ ≤ (8/7) * q^(2*j) := hw_le j
    have hsum_le : ∑ j ∈ Finset.Ico (2*m+2) (n+1),
        w j * ∏ h ∈ Finset.Ico j n, c h ≤
        ∑ j ∈ Finset.Ico (2*m+2) (n+1), (8/7) * q^(2*j) :=
      Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum_le
    have hgeom_le : ∑ j ∈ Finset.Ico (2*m+2) (n+1), q^(2*j) ≤ 1/15 := by
      have hsub : ∑ j ∈ Finset.Ico (2*m+2) (n+1), q^(2*j) ≤
          ∑ j ∈ Finset.Ico 1 (n+1), q^(2*j) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          have hj1 : 1 ≤ j := by
            have := (Finset.mem_Ico.mp hj).1
            omega
          exact Finset.mem_Ico.mpr ⟨hj1, (Finset.mem_Ico.mp hj).2⟩
        · intro j hj hjnot
          exact pow_nonneg hq0.le _
      have h2 : ∑ j ∈ Finset.Ico 1 (n+1), q^(2*j) ≤ q^2 / (1 - q^2) := by
        have hgeom : ∑ j ∈ Finset.Ico 1 (n+1), q^(2*j) =
            q^2 * (∑ k ∈ Finset.range n, (q^2)^k) := by
          rw [Finset.sum_Ico_eq_sum_range]
          simp only [Nat.add_sub_cancel]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [show 2*(1+k) = 2 + 2*k by ring, pow_add]
          ring
        rw [hgeom]
        have hq2_lt : q^2 < 1 := pow_lt_one₀ hq0.le hq1' (by norm_num)
        have hq2_pos : 0 < q^2 := pow_pos hq0 2
        have hq2ne : q^2 ≠ 1 := ne_of_lt hq2_lt
        have hgeom2 : ∑ k ∈ Finset.range n, (q^2)^k = (1 - (q^2)^n) / (1 - q^2) := by
          have h := geom_sum_mul (q^2) n
          rw [eq_div_iff (sub_ne_zero.mpr hq2ne.symm)]
          linarith [h]
        rw [hgeom2]
        have hpos : 0 < 1 - q^2 := by linarith
        rw [show q^2 * ((1 - (q^2)^n) / (1 - q^2)) =
            (q^2 * (1 - (q^2)^n)) / (1 - q^2) by ring]
        have h1 : q^2 * (1 - (q^2)^n) ≤ q^2 := by
          have hle : 1 - (q^2)^n ≤ 1 := by
            linarith [pow_nonneg hq2_pos.le n]
          exact mul_le_of_le_one_right hq2_pos.le hle
        exact div_le_div_of_nonneg_right h1 hpos.le
      have h3 : q^2 / (1 - q^2) ≤ 1/15 := by
        have hpos : 0 < 1 - q^2 := by
          have hq2_lt : q^2 < 1 := pow_lt_one₀ hq0.le hq1' (by norm_num)
          linarith
        rw [div_le_iff₀ hpos]
        nlinarith [hq0, hq1]
      linarith
    nlinarith [hsum_le, hgeom_le]
  -- The key decomposition `S = Q * T + R`.
  have hkey : S = Q * T + R := by
    dsimp [S]
    have hsplit : ∑ j ∈ Finset.range (n+1), w j * ∏ h ∈ Finset.Ico j n, c h =
        (∑ j ∈ Finset.Ico 0 (2*m+2), w j * ∏ h ∈ Finset.Ico j n, c h) +
        (∑ j ∈ Finset.Ico (2*m+2) (n+1), w j * ∏ h ∈ Finset.Ico j n, c h) := by
      rw [Finset.range_eq_Ico]
      rw [← Finset.sum_Ico_consecutive (fun j : ℕ => w j * ∏ h ∈ Finset.Ico j n, c h)
        (by omega : 0 ≤ 2*m+2) (by omega : 2*m+2 ≤ n+1)]
    rw [hsplit]
    have hR_eq : R = ∑ j ∈ Finset.Ico (2*m+2) (n+1), w j * ∏ h ∈ Finset.Ico j n, c h := rfl
    rw [hR_eq]
    have hPdecomp (j : ℕ) (hj : j ∈ Finset.Ico 0 (2*m+2)) :
        (∏ h ∈ Finset.Ico j n, c h) =
          (∏ h ∈ Finset.Ico j (2*m+1), c h) * Q := by
      have hj' : j ≤ 2*m+1 := by
        have := (Finset.mem_Ico.mp hj).2
        omega
      have h2 : 2*m+1 ≤ n := by omega
      rw [← Finset.prod_Ico_consecutive (fun h : ℕ => c h) hj' h2]
    have hfirst : ∑ j ∈ Finset.Ico 0 (2*m+2), w j * ∏ h ∈ Finset.Ico j n, c h =
        Q * T := by
      have hsum : ∑ j ∈ Finset.Ico 0 (2*m+2), w j * ∏ h ∈ Finset.Ico j n, c h =
          Q * ∑ j ∈ Finset.Ico 0 (2*m+2), w j * ∏ h ∈ Finset.Ico j (2*m+1), c h := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hPdecomp j hj]
        ring
      rw [hsum]
    rw [hfirst]
  -- Conclusion.
  have hS : S < 0 := by
    rw [hkey]
    have h1 : Q * T ≤ -Q := by
      have := mul_le_mul_of_nonneg_left hT_le hQ_pos.le
      linarith
    have h2 : -Q + R ≤ -(2:ℝ)/3 + 8/105 := by linarith
    have h3 : -(2:ℝ)/3 + 8/105 < 0 := by norm_num
    linarith
  change (ch13P (q : ℂ) n (a : ℂ)).re < 0
  unfold ch13P
  rw [t1383_cast_pow q 2 2 hq2, hsum_real, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_neg_of_pos_of_neg hpref hS

theorem theorem_13_8_3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (m n : ℕ) (hm : 2 * m + 1 < n) :
    (ch13P (q : ℂ) n ((-(q ^ (4 * m + 2))⁻¹ : ℝ) : ℂ)).re < 0 := by
  exact ch13P_even_grid_neg q hq0 hq1 m n hm.le

end RamanujanLostNotebook.PartI


