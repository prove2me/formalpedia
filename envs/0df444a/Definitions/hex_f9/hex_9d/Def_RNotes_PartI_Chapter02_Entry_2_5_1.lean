-- Prove2me | Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
-- name    : RNotes_PartI_Chapter02_Entry_2_5_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:43:35.822929+00:00
-- url     : https://prove2.me/theorems/f99df906-2b82-5389-b676-44fed6c8a69d
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_5_1
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_5_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 90 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_5_1 of the rnote repository at 70aab5fc.

import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.5.1

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed pages 75--76
(one-based PDF pages 85--86); lost notebook p. 46.
Candidates: `AB-LN-P1-C02-ENTRY-02.05.01-P01` ... `-P04` (parts (i)--(iv)).

Note: This file contains partial proofs with `sorry` (part04_quartic, part04_of_le).
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-
Verbatim (rendered pages read by eye):

    Entry 2.5.1 (p. 46). Let
      t₁ := t₁(q) := q^{1/6} χ(-q)/χ(-q^5)   and   s₁ := s₁(q) := φ(-q)/φ(-q^5).   (2.5.1)
    Then
      (i)   f(-q)/(q^{1/6} f(-q^5)) = s₁/t₁,
      (ii)  f(-q^2)/(q^{1/3} f(-q^10)) = s₁/t₁^2,
      (iii) ψ(q)/(√q ψ(q^5)) = s₁/t₁^3,
      (iv)  s₁^2 = ½((1 + t₁^6) + √((1 + t₁^6)^2 - 20 t₁^6)).

No domain is printed; the fractional powers make the real interval `0 < q < 1`
the unambiguous reading, and that is the domain used here.

## Numerical check (mpmath, 40 digits)

* (i), (ii), (iii): residuals ≤ 3.3e-40 at q = 0.1, 0.37, 0.6.  Verdict: TRUE.
* (iv): residual 1.8e-40 at q = 0.1, but -0.835 at q = 0.37, -0.996 at
  q = 0.6, -0.321 at q = 0.2.  Verdict for the literal statement on `0 < q < 1`: FALSE.

Diagnosis of (iv).  The book's proof (p. 77) derives the quartic
`s^4 - (1 + t^6) s^2 + 5 t^6 = 0`, which holds for all tested q (residual ≤ 5e-41),
and then picks the `+` root.  But `t₁(q)` is not monotone on `(0,1)`: it rises
from 0 to its maximum `(√5 - 1)/2` (where the discriminant `(1+t^6)^2 - 20t^6`
vanishes) and then decreases, and `s₁^2` continues along the `-` root.  The
crossover is at `q* = exp(-π√(2/5)) ≈ 0.1371174` (bisection gives
0.13711741818, the closed form 0.13711741819).  So (iv) holds exactly on
`0 < q ≤ q*` and fails on `q* < q < 1`.  Ramanujan's original form (2.5.2) is
equivalent to (iv) on the same branch (residual 6.9e-41 at q = 0.1).

The file therefore records:
* `part01`, `part02`, `part03`: (i)--(iii) on `0 < q < 1` (numerically TRUE),
  **proved** from Euler's identity (2.5.4) and the even/odd splitting of
  `(q;q)_∞` (`RNotes.PartI.Chapter02.QPochRLemmas`), as in the book's proof;
* `part04LiteralStatement` and `not_part04LiteralStatement` (counterexample q = 1/5);
* `part04_quartic`: the quartic of the book's proof, on all of `0 < q < 1`;
* `part04_eventually`: (iv) for all sufficiently small `q > 0`, the range in
  which the printed root choice is correct ("since t and s approach 0 and 1").
-/

namespace RNotes.PartI.Chapter02.Entry_2_5_1

open Filter RNotes.PartI.Chapter02

/-- `t₁(q) = q^{1/6} χ(-q)/χ(-q^5)`, (2.5.1). -/
noncomputable def t1 (q : ℝ) : ℝ :=
  q ^ ((1 : ℝ) / 6) * chi (-q) / chi (-q ^ 5)

/-- `s₁(q) = φ(-q)/φ(-q^5)`, (2.5.1). -/
noncomputable def s1 (q : ℝ) : ℝ :=
  phi (-q) / phi (-q ^ 5)

/-- Common reduction of the products in Entry 2.5.1 to four positive atoms. -/
private theorem atoms (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let A := qPochR q (q ^ 2)
    let B := qPochR (q ^ 2) (q ^ 2)
    let C := qPochR (q ^ 5) ((q ^ 5) ^ 2)
    let D := qPochR ((q ^ 5) ^ 2) ((q ^ 5) ^ 2)
    0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
    qPochR q q = A * B ∧ qPochR (q ^ 5) (q ^ 5) = C * D ∧
    qPochR (-q) q = A⁻¹ ∧ qPochR (-(q ^ 5)) (q ^ 5) = C⁻¹ := by
  intro A B C D
  have hq : |q| < 1 := by rw [abs_of_pos hq0]; exact hq1
  have hq2 : |q ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by norm_num)
  have hq5 : |q ^ 5| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by norm_num)
  have hq10 : |(q ^ 5) ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hq5 (by norm_num)
  have hA := qPochR_pos q (q ^ 2) hq hq2
  have hC := qPochR_pos (q ^ 5) ((q ^ 5) ^ 2) hq5 hq10
  refine ⟨hA, qPochR_pos _ _ hq2 hq2, hC, qPochR_pos _ _ hq10 hq10,
    qPochR_self_even_odd q hq, qPochR_self_even_odd (q ^ 5) hq5, ?_, ?_⟩
  · exact eq_inv_of_mul_eq_one_left (qPochR_euler q hq)
  · exact eq_inv_of_mul_eq_one_left (qPochR_euler (q ^ 5) hq5)

/-- Entry 2.5.1 (i). -/
theorem part01 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    f (-q) / (q ^ ((1 : ℝ) / 6) * f (-q ^ 5)) = s1 q / t1 q := by
  obtain ⟨hA, hB, hC, hD, h1, h5, hE, hF⟩ := atoms q hq0 hq1
  have hr : 0 < q ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hq0 _
  simp only [f, s1, t1, phi, chi, neg_neg, neg_sq]
  rw [h1, h5, hE, hF]
  field_simp

/-- Entry 2.5.1 (ii). -/
theorem part02 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    f (-q ^ 2) / (q ^ ((1 : ℝ) / 3) * f (-q ^ 10)) = s1 q / t1 q ^ 2 := by
  obtain ⟨hA, hB, hC, hD, h1, h5, hE, hF⟩ := atoms q hq0 hq1
  have hr : 0 < q ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hq0 _
  have hr2 : (q ^ ((1 : ℝ) / 6)) ^ 2 = q ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  have h10 : q ^ 10 = (q ^ 5) ^ 2 := by ring
  simp only [f, s1, t1, phi, chi, neg_neg, neg_sq]
  rw [h10, h1, h5, hE, hF, ← hr2]
  have hC' : qPochR (q ^ 5) (q ^ 10) ≠ 0 := by rw [h10]; exact hC.ne'
  have hD' : qPochR (q ^ 10) (q ^ 10) ≠ 0 := by rw [h10]; exact hD.ne'
  field_simp

/-- Entry 2.5.1 (iii). -/
theorem part03 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    psi q / (Real.sqrt q * psi (q ^ 5)) = s1 q / t1 q ^ 3 := by
  obtain ⟨hA, hB, hC, hD, h1, h5, hE, hF⟩ := atoms q hq0 hq1
  have hr : 0 < q ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hq0 _
  have hr3 : (q ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  simp only [psi, s1, t1, phi, chi, neg_neg, neg_sq]
  rw [h1, h5, hE, hF, ← hr3]
  field_simp

/-- m5Ratio machinery for Entry 2.5.1 refutation (Q16978). -/
private theorem m5_pow_lt {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    {n : ℕ} (hn : n ≠ 0) : q ^ n < 1 :=
  pow_lt_one₀ h0.le h1 hn

private theorem m5_abs_pow_lt {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    {n : ℕ} (hn : n ≠ 0) : |q ^ n| < 1 := by
  rw [abs_of_pos (pow_pos h0 n)]
  exact m5_pow_lt h0 h1 hn

private noncomputable def m5P (q : ℝ) (a b : ℕ) : ℝ :=
  qPochR (q ^ a) (q ^ b)

private noncomputable def m5Prefix (q : ℝ) (a b n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (1 - q ^ (a + b*k))

private theorem m5P_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : 0 < m5P q a b :=
  qPochR_pos _ _ (m5_abs_pow_lt h0 h1 ha) (m5_abs_pow_lt h0 h1 hb)

private theorem m5_prefix_tendsto {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    (a b : ℕ) (hb : b ≠ 0) :
    Tendsto (m5Prefix q a b) atTop (nhds (m5P q a b)) := by
  -- m5P q a b = qPochR (q^a) (q^b) = ∏' n, (1 - q^a * (q^b)^n)
  -- m5Prefix q a b n = ∏ k in range n, (1 - q^(a + b*k))
  -- We need to show these are the same by rewriting q^(a+b*k) = q^a * (q^b)^k
  have h := (qPochR_multipliable (q^a) (q^b)
    (m5_abs_pow_lt h0 h1 hb)).tendsto_prod_tprod_nat
  -- Show the functions are equal pointwise
  have hfun : m5Prefix q a b = fun n => ∏ i ∈ Finset.range n, (1 - q^a * (q^b)^i) := by
    funext n
    simp [m5Prefix]
    congr 1
    ext i
    rw [pow_add, pow_mul]
  -- Show the limits are equal
  have hlim : m5P q a b = ∏' (i : ℕ), (1 - q^a * (q^b)^i) := by
    simp [m5P, qPochR]
  rw [hfun, hlim]
  exact h

private def m5geom (x : ℝ) : ℝ := 1+x+x^2+x^3+x^4

private theorem m5geom_pos {x : ℝ} (hx : 0 ≤ x) : 0 < m5geom x := by
  unfold m5geom
  positivity

private theorem m5geom_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ m5geom x := by
  unfold m5geom
  linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]

private theorem m5geom_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    m5geom x ≤ m5geom y := by
  unfold m5geom
  linarith [pow_le_pow_left₀ hx hxy 2, pow_le_pow_left₀ hx hxy 3,
    pow_le_pow_left₀ hx hxy 4]

private noncomputable def m5factor (x : ℝ) : ℝ := 1 / m5geom x

private theorem m5factor_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < m5factor x := one_div_pos.mpr (m5geom_pos hx)

private theorem m5factor_le_one {x : ℝ} (hx : 0 ≤ x) :
    m5factor x ≤ 1 := by
  unfold m5factor
  apply (div_le_iff₀ (m5geom_pos hx)).2
  simpa using m5geom_ge_one hx

private theorem m5factor_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    m5factor y ≤ m5factor x :=
  one_div_le_one_div_of_le (m5geom_pos hx) (m5geom_mono hx hxy)

private theorem m5factor_eq_div {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    m5factor x = (1-x)/(1-x^5) := by
  have h5 : x^5 < 1 := pow_lt_one₀ h0 h1 (by decide)
  unfold m5factor m5geom
  have hg : 1+x+x^2+x^3+x^4 ≠ 0 := (m5geom_pos h0).ne'
  field_simp [hg, (sub_pos.mpr h5).ne'] <;> ring

private noncomputable def m5RatioPrefix (q : ℝ) (a b n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, m5factor (q ^ (a + b*k))

private noncomputable def m5Ratio (q : ℝ) (a b : ℕ) : ℝ :=
  m5P q a b / m5P (q^5) a b

private theorem m5RatioPrefix_eq {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    (a b n : ℕ) (ha : a ≠ 0) :
    m5RatioPrefix q a b n = m5Prefix q a b n / m5Prefix (q^5) a b n := by
  induction n with
  | zero => simp [m5RatioPrefix, m5Prefix]
  | succ n ih =>
    simp only [m5RatioPrefix, m5Prefix, Finset.prod_range_succ]
    have hi : (∏ k ∈ Finset.range n, m5factor (q ^ (a+b*k))) =
        (∏ k ∈ Finset.range n, (1-q^(a+b*k))) /
          (∏ k ∈ Finset.range n, (1-(q^5)^(a+b*k))) := ih
    rw [hi, m5factor_eq_div (pow_nonneg h0.le _) (m5_pow_lt h0 h1 (by omega))]
    have he : (q^5)^(a+b*n) = (q^(a+b*n))^5 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 5]
    rw [he, div_mul_div_comm]

private theorem m5Ratio_tendsto {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Tendsto (m5RatioPrefix q a b) atTop (nhds (m5Ratio q a b)) := by
  have h50 : 0 < q^5 := pow_pos h0 _
  have h51 : q^5 < 1 := m5_pow_lt h0 h1 (by decide)
  have h := (m5_prefix_tendsto h0 h1 a b hb).div
    (m5_prefix_tendsto h50 h51 a b hb) (m5P_pos h50 h51 ha hb).ne'
  exact h.congr fun n => (m5RatioPrefix_eq h0 h1 a b n ha).symm

private theorem m5Ratio_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : 0 < m5Ratio q a b :=
  div_pos (m5P_pos h0 h1 ha hb)
    (m5P_pos (pow_pos h0 5) (m5_pow_lt h0 h1 (by decide)) ha hb)

private theorem m5RatioPrefix_nonneg {q : ℝ} (h0 : 0 ≤ q)
    (a b n : ℕ) : 0 ≤ m5RatioPrefix q a b n := by
  unfold m5RatioPrefix
  exact Finset.prod_nonneg fun k _ => (m5factor_pos (pow_nonneg h0 _)).le

private theorem m5RatioPrefix_le_one {q : ℝ} (h0 : 0 ≤ q) (a b n : ℕ) :
    m5RatioPrefix q a b n ≤ 1 := by
  induction n with
  | zero => simp [m5RatioPrefix]
  | succ n ih =>
    have he : m5RatioPrefix q a b (n+1) =
        m5RatioPrefix q a b n * m5factor (q^(a+b*n)) := by
      simp [m5RatioPrefix, Finset.prod_range_succ]
    rw [he]
    calc
      _ ≤ m5RatioPrefix q a b n * 1 :=
        mul_le_mul_of_nonneg_left (m5factor_le_one (pow_nonneg h0 _))
          (m5RatioPrefix_nonneg h0 a b n)
      _ ≤ 1 := by simpa using ih

private theorem m5Ratio_le_one {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : m5Ratio q a b ≤ 1 :=
  le_of_tendsto (m5Ratio_tendsto h0 h1 a b ha hb)
    (Eventually.of_forall (m5RatioPrefix_le_one h0.le a b))

private theorem m5RatioPrefix_first {q : ℝ} (h0 : 0 ≤ q) (a b n : ℕ) :
    m5RatioPrefix q a b (n+1) ≤ m5factor (q^a) := by
  induction n with
  | zero => simp [m5RatioPrefix]
  | succ n ih =>
    have he : m5RatioPrefix q a b (n+1+1) =
        m5RatioPrefix q a b (n+1) * m5factor (q^(a+b*(n+1))) := by
      simp [m5RatioPrefix, Finset.prod_range_succ]
    rw [he]
    calc
      _ ≤ m5RatioPrefix q a b (n+1) * 1 :=
        mul_le_mul_of_nonneg_left (m5factor_le_one (pow_nonneg h0 _))
          (m5RatioPrefix_nonneg h0 a b (n+1))
      _ ≤ _ := by simpa using ih

private theorem m5Ratio_first {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    m5Ratio q a b ≤ m5factor (q^a) := by
  apply le_of_tendsto (m5Ratio_tendsto h0 h1 a b ha hb)
  refine eventually_atTop.2 ⟨1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact m5RatioPrefix_first h0.le a b n

private theorem m5Ratio_anti {p q : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) (hpq : p ≤ q)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    m5Ratio q a b ≤ m5Ratio p a b := by
  apply le_of_tendsto_of_tendsto (m5Ratio_tendsto hq hq1 a b ha hb)
    (m5Ratio_tendsto hp hp1 a b ha hb)
  apply Eventually.of_forall
  intro n
  unfold m5RatioPrefix
  apply Finset.prod_le_prod
  · intro i _
    exact (m5factor_pos (pow_nonneg hq.le _)).le
  · intro i _
    exact m5factor_anti (pow_nonneg hp.le _) (pow_le_pow_left₀ hp.le hpq _)

/-- Odd and even atom ratios. -/
noncomputable def oddRatio251 (q : ℝ) : ℝ := m5Ratio q 1 2
noncomputable def evenRatio251 (q : ℝ) : ℝ := m5Ratio q 2 2

theorem s1_eq_ratios251 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    s1 q = oddRatio251 q ^ 2 * evenRatio251 q := by
  obtain ⟨hA,hB,hC,hD,hE,hF,hN,hM⟩ := atoms q h0 h1
  simp only [s1, phi, neg_neg]
  rw [hE,hF,hN,hM]
  simp only [oddRatio251,evenRatio251,m5Ratio,m5P,pow_one]
  field_simp [hA.ne',hB.ne',hC.ne',hD.ne'] <;> ring

theorem t1_eq_ratios251 (q : ℝ) :
    t1 q = q ^ ((1 : ℝ)/6) * oddRatio251 q := by
  simp only [t1,chi,neg_neg,neg_sq,oddRatio251,m5Ratio,m5P,pow_one]
  ring

theorem s1_pos251 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < s1 q := by
  rw [s1_eq_ratios251 q h0 h1]
  exact mul_pos (pow_pos (m5Ratio_pos h0 h1 (by decide) (by decide)) 2)
    (m5Ratio_pos h0 h1 (by decide) (by decide))

theorem t1_pos251 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < t1 q := by
  rw [t1_eq_ratios251]
  exact mul_pos (Real.rpow_pos_of_pos h0 _)
    (m5Ratio_pos h0 h1 (by decide) (by decide))

/-- The sixth power eliminates the only fractional power in t1. -/
theorem t1_six251 (q : ℝ) (h0 : 0 < q) :
    t1 q ^ 6 = q * oddRatio251 q ^ 6 := by
  have hr : (q ^ ((1 : ℝ)/6)) ^ (6:ℕ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  rw [t1_eq_ratios251, mul_pow, hr]

/-- The right-hand side of Entry 2.5.1 (iv) as a function of `t = t₁`. -/
noncomputable def part04Rhs (t : ℝ) : ℝ :=
  1 / 2 * ((1 + t ^ 6) + Real.sqrt ((1 + t ^ 6) ^ 2 - 20 * t ^ 6))

/-- Entry 2.5.1 (iv), verbatim, on the whole interval `0 < q < 1`. -/
def part04LiteralStatement : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → s1 q ^ 2 = part04Rhs (t1 q)

/-- Independent exact rational witness: no quartic premise. -/
private theorem fifth_witness251 : s1 (1/5 : ℝ)^2 < 1/2 := by
  let q : ℝ := 1/5
  have h0 : 0 < q := by norm_num [q]
  have h1 : q < 1 := by norm_num [q]
  have ha0 : 0 < oddRatio251 q := m5Ratio_pos h0 h1 (by decide) (by decide)
  have hb0 : 0 < evenRatio251 q := m5Ratio_pos h0 h1 (by decide) (by decide)
  have ha : oddRatio251 q ≤ 5/6 := by
    calc
      oddRatio251 q ≤ m5factor (q^1) := m5Ratio_first h0 h1 (by decide) (by decide)
      _ ≤ _ := by norm_num [q, m5factor, m5geom]
  have hb : evenRatio251 q ≤ 1 := m5Ratio_le_one h0 h1 (by decide) (by decide)
  have hs : s1 q ≤ 25/36 := by
    rw [s1_eq_ratios251 q h0 h1]
    calc
      _ ≤ (5/6 : ℝ)^2 * 1 :=
        mul_le_mul (pow_le_pow_left₀ ha0.le ha 2) hb hb0.le (by norm_num)
      _ = _ := by norm_num
  have hs0 := (s1_pos251 q h0 h1).le
  have hs2 := pow_le_pow_left₀ hs0 hs 2
  change s1 q ^ 2 < 1/2
  nlinarith

/-- The literal (iv) fails at `q = 1/5`: numerically `s₁^2 = 0.36432` while the
printed right-hand side is `0.68564` (the other root of the quartic). -/
theorem not_part04LiteralStatement : ¬ part04LiteralStatement := by
  intro h
  have he := h (1/5 : ℝ) (by norm_num) (by norm_num)
  have hr : (1/2 : ℝ) ≤ part04Rhs (t1 (1/5)) := by
    unfold part04Rhs
    have ht : 0 ≤ t1 (1/5 : ℝ)^6 := by positivity
    have hs := Real.sqrt_nonneg ((1+t1 (1/5 : ℝ)^6)^2-20*t1 (1/5 : ℝ)^6)
    linarith
  rw [← he] at hr
  exact (not_le_of_gt fifth_witness251) hr

/-- Euler product E(q) = (q;q)_∞ for Entry 2.5.1 quartic certificate. -/
noncomputable def E251 (q : ℝ) : ℝ := qPochR q q

theorem E251_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < E251 q :=
  qPochR_pos _ _ (by simpa [abs_of_pos h0] using h1)
    (by simpa [abs_of_pos h0] using h1)

/-- Euler product expression for s₁. -/
theorem s_euler251 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    s1 q = E251 q ^ 2 * E251 (q^10) /
      (E251 (q^2) * E251 (q^5)^2) := by
  obtain ⟨hA,hB,hC,hD,hE,hF,hN,hM⟩ := atoms q h0 h1
  have h10 : q^10 = (q^5)^2 := by ring
  simp only [E251,s1,phi,neg_neg]
  rw [h10,hE,hF,hN,hM]
  field_simp [hA.ne',hB.ne',hC.ne',hD.ne'] <;> ring

/-- Euler product expression for t₁^6. -/
theorem t_euler251 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    t1 q ^ 6 = q * (E251 q * E251 (q^10) /
      (E251 (q^2) * E251 (q^5)))^6 := by
  obtain ⟨hA,hB,hC,hD,hE,hF,hN,hM⟩ := atoms q h0 h1
  have h10 : q^10 = (q^5)^2 := by ring
  rw [t1_six251 q h0]
  simp only [oddRatio251,m5Ratio,m5P,E251,pow_one]
  rw [h10,hE,hF]
  have hcancel (a b c d : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
      a/c = a*b*d/(b*(c*d)) := by
    field_simp [hb,hc,hd] <;> ring
  exact congrArg (fun x : ℝ => q*x^6)
    (hcancel (qPochR q (q^2)) (qPochR (q^2) (q^2))
      (qPochR (q^5) ((q^5)^2)) (qPochR ((q^5)^2) ((q^5)^2))
      hB.ne' hC.ne' hD.ne')

/-- The degree-(2,5) eta-product identity (E25) at level 10. -/
def EulerIdentity251 : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 →
    let X := E251 q
    let Y := E251 (q^2)
    let Z := E251 (q^5)
    let W := E251 (q^10)
    X^4*Y^4*Z^2*W^2 - Y^6*Z^6 - q*X^6*W^6
      + 5*q*X^2*Y^2*Z^4*W^4 = 0

/-- Quartic conditional on the eta-product certificate. -/
theorem part04_quartic_of_EulerIdentity251
    (hc : EulerIdentity251) (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    s1 q ^ 4 - (1+t1 q ^ 6)*s1 q ^ 2 + 5*t1 q ^ 6 = 0 := by
  let X := E251 q
  let Y := E251 (q^2)
  let Z := E251 (q^5)
  let W := E251 (q^10)
  have hY : Y ≠ 0 := (E251_pos _ (pow_pos h0 _) (m5_pow_lt h0 h1 (by decide))).ne'
  have hZ : Z ≠ 0 := (E251_pos _ (pow_pos h0 _) (m5_pow_lt h0 h1 (by decide))).ne'
  have he : X^4*Y^4*Z^2*W^2 - Y^6*Z^6 - q*X^6*W^6
      + 5*q*X^2*Y^2*Z^4*W^4 = 0 := hc q h0 h1
  have hs : s1 q = X^2*W/(Y*Z^2) := s_euler251 q h0 h1
  have ht : t1 q^6 = q*(X*W/(Y*Z))^6 := t_euler251 q h0 h1
  have hm :
      (s1 q ^ 4 - (1+t1 q ^ 6)*s1 q ^ 2 + 5*t1 q ^ 6) *
        (Y^8*Z^10) =
      X^4*W^2*(X^4*Y^4*Z^2*W^2 - Y^6*Z^6 - q*X^6*W^6
        + 5*q*X^2*Y^2*Z^4*W^4) := by
    rw [hs,ht]
    field_simp [hY,hZ] <;> ring
  rw [he,mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_right
    (mul_ne_zero (pow_ne_zero _ hY) (pow_ne_zero _ hZ))

/-- Reusable discriminant equality, independent of which root is selected. -/
private theorem part04_discriminant251 (hc : EulerIdentity251)
    (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (1+t1 q^6)^2 - 20*t1 q^6 = (2*s1 q^2-1-t1 q^6)^2 := by
  have hQ := part04_quartic_of_EulerIdentity251 hc q h0 h1
  linear_combination -4*hQ

/-- The invariant J₂₅₁(q) = (ab²)²/q where a=oddRatio, b=evenRatio. -/
noncomputable def J251 (q : ℝ) : ℝ :=
  (oddRatio251 q * evenRatio251 q^2)^2 / q

theorem s_four251 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    s1 q^4 = J251 q * t1 q^6 := by
  rw [s1_eq_ratios251 q h0 h1, t1_six251 q h0, J251]
  field_simp [h0.ne'] <;> ring

theorem J251_anti {p q : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) (hpq : p ≤ q) :
    J251 q ≤ J251 p := by
  have ha : oddRatio251 q ≤ oddRatio251 p :=
    m5Ratio_anti hp hp1 hq hq1 hpq (by decide) (by decide)
  have hb : evenRatio251 q ≤ evenRatio251 p :=
    m5Ratio_anti hp hp1 hq hq1 hpq (by decide) (by decide)
  have ha0 : 0 < oddRatio251 q := m5Ratio_pos hq hq1 (by decide) (by decide)
  have hb0 : 0 < evenRatio251 q := m5Ratio_pos hq hq1 (by decide) (by decide)
  have hap : 0 < oddRatio251 p := m5Ratio_pos hp hp1 (by decide) (by decide)
  have hmul := mul_le_mul ha (pow_le_pow_left₀ hb0.le hb 2)
    (sq_nonneg (evenRatio251 q)) hap.le
  have hsq := pow_le_pow_left₀ (mul_nonneg ha0.le (sq_nonneg (evenRatio251 q))) hmul 2
  unfold J251
  calc
    _ ≤ (oddRatio251 p * evenRatio251 p^2)^2 / q :=
      div_le_div_of_nonneg_right hsq hq.le
    _ ≤ _ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hp hpq) (sq_nonneg _)

/-- Sign of 2s₁²-1-t₁⁶ conditional on J₂₅₁ ≥ 5. -/
theorem part04_sign_of_J251 (hc : EulerIdentity251)
    (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (hJ : 5 ≤ J251 q) :
    0 ≤ 2*s1 q^2-1-t1 q^6 := by
  have hQ := part04_quartic_of_EulerIdentity251 hc q h0 h1
  have hs := s1_pos251 q h0 h1
  have ht : 0 ≤ t1 q^6 := by positivity
  have he : s1 q^2*(2*s1 q^2-1-t1 q^6) = s1 q^4-5*t1 q^6 := by
    linear_combination hQ
  have hb : 0 ≤ s1 q^4-5*t1 q^6 := by
    rw [s_four251 q h0 h1]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hJ ht)
  rw [← he] at hb
  exact nonneg_of_mul_nonneg_right hb (pow_pos hs 2)

/-- Root selection conditional on sign. -/
theorem part04_root_of_sign251 (hc : EulerIdentity251)
    (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (hsgn : 0 ≤ 2*s1 q^2-1-t1 q^6) :
    s1 q^2 = part04Rhs (t1 q) := by
  unfold part04Rhs
  rw [part04_discriminant251 hc q h0 h1, Real.sqrt_sq_eq_abs,
    abs_of_nonneg hsgn]
  ring

/-- The exact branch threshold q* = exp(-π√(2/5)). -/
noncomputable def cutoff251 : ℝ := Real.exp (-Real.pi * Real.sqrt (2/5))
noncomputable def y0251 : ℝ := 1 / Real.sqrt 10
noncomputable def nome251 (y : ℝ) : ℝ := Real.exp (-2*Real.pi*y)

theorem y0251_pos : 0 < y0251 := by
  unfold y0251
  exact one_div_pos.mpr (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 10))
theorem y0251_sq : y0251^2 = 1/10 := by
  unfold y0251
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]

theorem nome251_pos (y : ℝ) : 0 < nome251 y := Real.exp_pos _
theorem nome251_lt_one (y : ℝ) (hy : 0 < y) : nome251 y < 1 := by
  unfold nome251
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, mul_pos Real.pi_pos hy])

theorem nome_y0251 : nome251 y0251 = cutoff251 := by
  have h2 : (2*y0251)^2 = (Real.sqrt (2/5))^2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/5)]
    calc
      _ = 4*y0251^2 := by ring
      _ = _ := by rw [y0251_sq]; norm_num
  have hpos : 0 < 2*y0251 + Real.sqrt (2/5) := by
    linarith [y0251_pos, Real.sqrt_nonneg (2/5)]
  have hdiff : (2*y0251-Real.sqrt (2/5))*(2*y0251+Real.sqrt (2/5)) = 0 := by
    linear_combination h2
  have he : 2*y0251 = Real.sqrt (2/5) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
  unfold nome251 cutoff251
  congr 1
  rw [← he]
  ring

theorem cutoff251_pos : 0 < cutoff251 := Real.exp_pos _
theorem cutoff251_lt_one : cutoff251 < 1 := by
  rw [← nome_y0251]
  exact nome251_lt_one _ y0251_pos

theorem nome251_mul_nat (y : ℝ) (n : ℕ) :
    nome251 ((n : ℝ)*y) = nome251 y ^ n := by
  unfold nome251
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Real eta function η(iy) for the S-transform. -/
noncomputable def etaR251 (y : ℝ) : ℝ :=
  Real.exp (-Real.pi*y/12) * E251 (nome251 y)

private def iz251 (y : ℝ) : ℂ := (y : ℂ) * Complex.I

private theorem E251_cast (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (E251 x : ℂ) = ∏' n : ℕ, (1 - (x : ℂ)^(n+1)) := by
  have hp := (qPochR_multipliable x x
    (by simpa [abs_of_pos h0] using h1)).hasProd
  have hm := hp.map Complex.ofRealHom Complex.continuous_ofReal
  have hh : HasProd (fun n : ℕ => 1-(x:ℂ)^(n+1)) (E251 x : ℂ) := by
    simpa [E251,qPochR,Function.comp_def,Complex.ofRealHom,pow_succ'] using hm
  exact hh.tprod_eq.symm

theorem etaR251_cast (y : ℝ) (hy : 0 < y) :
    (etaR251 y : ℂ) = ModularForm.eta (iz251 y) := by
  rw [RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct]
  unfold RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct
    RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct
    RNotes.PartIII.Chapter06.EtaProductPhase.q
  have harg1 : (Real.pi:ℂ)*Complex.I*iz251 y/12 =
      ((-Real.pi*y/12 : ℝ):ℂ) := by
    unfold iz251
    push_cast
    calc
      _ = (Real.pi : ℂ)*(y : ℂ)*(Complex.I*Complex.I)/12 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have harg2 : 2*(Real.pi:ℂ)*Complex.I*iz251 y =
      ((-2*Real.pi*y : ℝ):ℂ) := by
    unfold iz251
    push_cast
    calc
      _ = 2*(Real.pi : ℂ)*(y : ℂ)*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [harg1,harg2,← Complex.ofReal_exp,← Complex.ofReal_exp]
  rw [etaR251, Complex.ofReal_mul, E251_cast _ (nome251_pos _) (nome251_lt_one _ hy)] <;> rfl

theorem etaR251_pos (y : ℝ) (hy : 0 < y) : 0 < etaR251 y :=
  mul_pos (Real.exp_pos _) (E251_pos _ (nome251_pos _) (nome251_lt_one _ hy))

theorem etaR251_inv (y : ℝ) (hy : 0 < y) :
    etaR251 (1/y) = Real.sqrt y * etaR251 y := by
  have hz : iz251 y ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (iz251 y).im
    simpa [iz251,Complex.mul_im] using hy
  have hS := RNotes.PartIII.Chapter06.EtaSTTransform.eta_S hz
  have hyC : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have harg : -1 / iz251 y = iz251 (1/y) := by
    unfold iz251
    push_cast
    field_simp [hyC,Complex.I_ne_zero] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hmult : -Complex.I * iz251 y = (y:ℂ) := by
    unfold iz251
    calc
      _ = -(y : ℂ)*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hroot : (y:ℂ)^((1:ℂ)/2) = ((Real.sqrt y : ℝ):ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le]
    norm_num
  rw [harg,hmult,hroot,← etaR251_cast _ (one_div_pos.mpr hy),
    ← etaR251_cast y hy, ← Complex.ofReal_mul] at hS
  exact_mod_cast hS

theorem etaR251_inv_sq (y : ℝ) (hy : 0 < y) :
    etaR251 (1/y)^2 = y*etaR251 y^2 := by
  rw [etaR251_inv y hy,mul_pow,Real.sq_sqrt hy.le]

private noncomputable def g251 (y : ℝ) : ℝ :=
  Real.exp (-Real.pi*y/12)

private lemma eta_scale251 (y : ℝ) (n : ℕ) :
    etaR251 ((n:ℝ)*y)=g251 y^n*E251 (nome251 y^n) := by
  unfold etaR251
  rw [← nome251_mul_nat y n]
  unfold g251
  rw [← Real.exp_nat_mul]
  congr 1
  congr 1
  ring

private lemma nome_g251 (y : ℝ) : nome251 y=g251 y^24 := by
  unfold nome251 g251
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma eta_B251 (y : ℝ) (hy : 0 < y) :
    etaR251 (20*y)*(etaR251 (4*y)^4*etaR251 (10*y)^2-
      etaR251 (20*y)^4*etaR251 (2*y)^2)=
        etaR251 (4*y)*etaR251 (2*y)*etaR251 (10*y)^5 := by
  let q := nome251 y
  let g := g251 y
  let U := E251 (q^4)
  let V := E251 (q^20)
  let Y := E251 (q^2)
  let W := E251 (q^10)
  have h : V*(U^4*W^2-q^2*V^4*Y^2)=U*Y*W^5 :=
    RNotes.PartI.Chapter02.Euler251Products.euler_B q (nome251_pos _) (nome251_lt_one _ hy)
  have hq : q=g^24 := nome_g251 y
  have ha : etaR251 (4*y)=g^4*U := by
    simpa only [Nat.cast_ofNat] using eta_scale251 y 4
  have hb : etaR251 (2*y)=g^2*Y := by
    simpa only [Nat.cast_ofNat] using eta_scale251 y 2
  have hc : etaR251 (20*y)=g^20*V := by
    simpa only [Nat.cast_ofNat] using eta_scale251 y 20
  have hd : etaR251 (10*y)=g^10*W := by
    simpa only [Nat.cast_ofNat] using eta_scale251 y 10
  rw [ha,hb,hc,hd]
  rw [hq] at h
  linear_combination g^56*h

/-- The exact eta reciprocal transform of the half-lattice difference. -/
private lemma eta_C251 (y : ℝ) (hy : 0 < y) :
    etaR251 y*(etaR251 y^4*etaR251 (10*y)^2-
      5*etaR251 (2*y)^2*etaR251 (5*y)^4)=
        -4*etaR251 (2*y)^5*etaR251 (5*y)*etaR251 (10*y) := by
  let t := 1/(20*y)
  have ht : 0 < t := by dsimp [t]; positivity
  have h := eta_B251 t ht
  have hy0 : y ≠ 0 := hy.ne'
  have h4 : 4*t=1/(5*y) := by dsimp [t]; field_simp [hy0] <;> ring
  have h2 : 2*t=1/(10*y) := by dsimp [t]; field_simp [hy0] <;> ring
  have h20 : 20*t=1/y := by dsimp [t]; field_simp [hy0] <;> ring
  have h10 : 10*t=1/(2*y) := by dsimp [t]; field_simp [hy0] <;> ring
  rw [h4,h2,h20,h10,
    etaR251_inv (5*y) (by positivity),
    etaR251_inv (10*y) (by positivity),
    etaR251_inv y hy,
    etaR251_inv (2*y) (by positivity)] at h
  let a := etaR251 y
  let b := etaR251 (2*y)
  let c := etaR251 (5*y)
  let d := etaR251 (10*y)
  let r := Real.sqrt y
  let s := Real.sqrt (2*y)
  let u := Real.sqrt (5*y)
  let v := Real.sqrt (10*y)
  have hr : r^2=y := Real.sq_sqrt hy.le
  have hs : s^2=2*y := Real.sq_sqrt (by positivity)
  have hu : u^2=5*y := Real.sq_sqrt (by positivity)
  have hv : v^2=10*y := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 hy
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hu0 : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hv0 : 0 < v := Real.sqrt_pos.2 (by positivity)
  have hroot : u*v*s=10*y*r := by
    have hsq : (u*v*s)^2=(10*y*r)^2 := by
      rw [mul_pow,mul_pow,hu,hv,hs,mul_pow,mul_pow,hr]
      ring
    have hh : (u*v*s-10*y*r)*(u*v*s+10*y*r)=0 := by
      linear_combination hsq
    have hp : 0 < u*v*s+10*y*r := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hp.ne')
  change (r*a)*((u*c)^4*(s*b)^2-(r*a)^4*(v*d)^2)=
    (u*c)*(v*d)*(s*b)^5 at h
  have h4u : u^4=(5*y)^2 := by rw [show u^4=(u^2)^2 by ring,hu]
  have h4r : r^4=y^2 := by rw [show r^4=(r^2)^2 by ring,hr]
  have h5s : s^5=(2*y)^2*s := by
    rw [show s^5=(s^2)^2*s by ring,hs]
  have hh : (10*y^3*r)*(a*(a^4*d^2-5*b^2*c^4)+4*b^5*c*d)=0 := by
    calc
      _ = -((r*a)*((u*c)^4*(s*b)^2-(r*a)^4*(v*d)^2)-
          (u*c)*(v*d)*(s*b)^5) := by
        simp only [mul_pow,h4u,h4r,h5s,hs,hv]
        rw [show u*c*(v*d)*((2 : ℝ)^2*y^2*s*b^5)=
          (u*v*s)*((2 : ℝ)^2*y^2*c*d*b^5) by ring,hroot]
        ring
      _ = 0 := by rw [h]; ring
  have hpos : 0 < 10*y^3*r := by positivity
  have hz := (mul_eq_zero.mp hh).resolve_left hpos.ne'
  change a*(a^4*d^2-5*b^2*c^4)=-4*b^5*c*d
  linarith

private lemma euler_C_at_nome251 (y : ℝ) (hy : 0 < y) :
    let q := nome251 y
    let X := E251 q
    let Y := E251 (q^2)
    let Z := E251 (q^5)
    let W := E251 (q^10)
    X*(X^4*W^2-5*Y^2*Z^4)=-4*Y^5*Z*W := by
  dsimp only
  let q := nome251 y
  let g := g251 y
  let X := E251 q
  let Y := E251 (q^2)
  let Z := E251 (q^5)
  let W := E251 (q^10)
  have hg : g ≠ 0 := Real.exp_ne_zero _
  have ha : etaR251 y=g*X := by
    simpa using eta_scale251 y 1
  have hb : etaR251 (2*y)=g^2*Y := by
    simpa only [Nat.cast_ofNat] using eta_scale251 y 2
  have hc : etaR251 (5*y)=g^5*Z := by
    simpa only [Nat.cast_ofNat] using eta_scale251 y 5
  have hd : etaR251 (10*y)=g^10*W := by
    simpa only [Nat.cast_ofNat] using eta_scale251 y 10
  have h := eta_C251 y hy
  rw [ha,hb,hc,hd] at h
  have hh : g^25*(X*(X^4*W^2-5*Y^2*Z^4)+4*Y^5*Z*W)=0 := by
    linear_combination h
  have hzero := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hg)
  change X*(X^4*W^2-5*Y^2*Z^4)=-4*Y^5*Z*W
  linarith

/-- Exact real nome surjectivity on (0,1), not numerical approximation. -/
private lemma nome_exists251 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ∃ y : ℝ, 0 < y ∧ nome251 y=q := by
  let y := -Real.log q/(2*Real.pi)
  have hp : 0 < 2*Real.pi := by positivity
  refine ⟨y,div_pos (neg_pos.mpr (Real.log_neg h0 h1)) hp,?_⟩
  unfold nome251
  have he : -2*Real.pi*y=Real.log q := by
    dsimp [y]
    field_simp [Real.pi_ne_zero] <;> ring
  rw [he,Real.exp_log h0]

/-- The exact proof of the eta-product identity (E25). -/
theorem eulerIdentity251 : EulerIdentity251 := by
  intro q h0 h1
  dsimp only
  let X := E251 q
  let Y := E251 (q^2)
  let Z := E251 (q^5)
  let W := E251 (q^10)
  have hA : Z*(X^4*W^2-Y^2*Z^4)=-4*q*X*Y*W^5 :=
    RNotes.PartI.Chapter02.Euler251Products.euler_A q h0 h1
  obtain ⟨y,hy,he⟩ := nome_exists251 q h0 h1
  have hC := euler_C_at_nome251 y hy
  dsimp only at hC
  rw [he] at hC
  change X*(X^4*W^2-5*Y^2*Z^4)=-4*Y^5*Z*W at hC
  change X^4*Y^4*Z^2*W^2-Y^6*Z^6-q*X^6*W^6+
    5*q*X^2*Y^2*Z^4*W^4=0
  linear_combination Y^4*Z*hA-q*X*W^4*hC

/-- The quartic `s^4 - (1 + t^6) s^2 + 5 t^6 = 0` from the book's proof of (iv)
(p. 77); numerically TRUE on the whole interval. -/
theorem part04_quartic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    s1 q ^ 4 - (1 + t1 q ^ 6) * s1 q ^ 2 + 5 * t1 q ^ 6 = 0 := by
  exact part04_quartic_of_EulerIdentity251 eulerIdentity251 q hq0 hq1

/-- Euler product expression for J₂₅₁. -/
theorem J251_euler (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    J251 q = (E251 q * E251 (q^2) /
      (E251 (q^5) * E251 (q^10)))^2 / q := by
  obtain ⟨hA,hB,hC,hD,hE,hF,hN,hM⟩ := atoms q h0 h1
  have h10 : q^10 = (q^5)^2 := by ring
  simp only [J251,oddRatio251,evenRatio251,m5Ratio,m5P,E251,pow_one]
  rw [h10,hE,hF]
  field_simp [hC.ne',hD.ne',h0.ne'] <;> ring

/-- J₂₅₁ in terms of eta quotients. -/
theorem J251_eta (y : ℝ) (hy : 0 < y) :
    J251 (nome251 y) =
      (etaR251 y*etaR251 (2*y)/(etaR251 (5*y)*etaR251 (10*y)))^2 := by
  let q := nome251 y
  have hq0 : 0 < q := nome251_pos _
  have hq1 : q < 1 := nome251_lt_one _ hy
  let a := Real.exp (-Real.pi*y/12)
  let b := Real.exp (-Real.pi*(2*y)/12)
  let c := Real.exp (-Real.pi*(5*y)/12)
  let d := Real.exp (-Real.pi*(10*y)/12)
  have hc : c ≠ 0 := Real.exp_ne_zero _
  have hd : d ≠ 0 := Real.exp_ne_zero _
  have h5 : E251 (q^5) ≠ 0 :=
    (E251_pos _ (pow_pos hq0 _) (m5_pow_lt hq0 hq1 (by decide))).ne'
  have h10 : E251 (q^10) ≠ 0 :=
    (E251_pos _ (pow_pos hq0 _) (m5_pow_lt hq0 hq1 (by decide))).ne'
  have hB : etaR251 (2*y) = b * E251 (q^2) := by
    unfold etaR251
    dsimp [b,q]
    rw [← nome251_mul_nat y 2]
    norm_num
  have hC : etaR251 (5*y) = c * E251 (q^5) := by
    unfold etaR251
    dsimp [c,q]
    rw [← nome251_mul_nat y 5]
    norm_num
  have hD : etaR251 (10*y) = d * E251 (q^10) := by
    unfold etaR251
    dsimp [d,q]
    rw [← nome251_mul_nat y 10]
    norm_num
  have hexp : (a*b)^2*q = (c*d)^2 := by
    dsimp [a,b,c,d,q,nome251]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hcoef : (a*b)^2 / (c*d)^2 = 1/q := by
    apply (eq_div_iff hq0.ne').2
    rw [div_mul_eq_mul_div]
    exact (div_eq_iff (pow_ne_zero _ (mul_ne_zero hc hd))).2
      (by simpa only [one_mul] using hexp)
  change J251 q = _
  rw [J251_euler q hq0 hq1, hB,hC,hD]
  change (E251 q*E251 (q^2)/(E251 (q^5)*E251 (q^10)))^2/q =
    (a*E251 q*(b*E251 (q^2))/(c*E251 (q^5)*(d*E251 (q^10))))^2
  calc
    _ = (1/q)*(E251 q*E251 (q^2)/(E251 (q^5)*E251 (q^10)))^2 := by ring
    _ = ((a*b)^2/(c*d)^2)*(E251 q*E251 (q^2)/(E251 (q^5)*E251 (q^10)))^2 := by
      rw [hcoef]
    _ = _ := by field_simp [hc,hd,h5,h10] <;> ring

/-- Exact endpoint identity: J₂₅₁(q*) = 5. -/
theorem J251_cutoff : J251 cutoff251 = 5 := by
  let y := y0251
  have hy : 0 < y := y0251_pos
  have hy2 : y^2 = 1/10 := y0251_sq
  have h10y : 1/y = 10*y := by
    apply (div_eq_iff hy.ne').2
    nlinarith [hy2]
  have h5y : 1/(2*y) = 5*y := by
    apply (div_eq_iff (mul_pos (by norm_num) hy).ne').2
    nlinarith [hy2]
  have hA := etaR251_inv_sq y hy
  have hB := etaR251_inv_sq (2*y) (by positivity)
  rw [h10y] at hA
  rw [h5y] at hB
  rw [← nome_y0251,J251_eta _ y0251_pos]
  change (etaR251 y*etaR251 (2*y)/(etaR251 (5*y)*etaR251 (10*y)))^2 = 5
  rw [div_pow,mul_pow,mul_pow,hA,hB]
  have hne : (2*y * etaR251 (2*y)^2) * (y * etaR251 y^2) ≠ 0 := by
    have h1 := etaR251_pos y hy
    have h2 := etaR251_pos (2*y) (by positivity)
    positivity
  apply (div_eq_iff hne).2
  calc
    etaR251 y^2*etaR251 (2*y)^2 =
        (10*y^2)*(etaR251 y^2*etaR251 (2*y)^2) := by rw [hy2]; ring
    _ = _ := by ring

theorem J251_ge_at_cutoff (q : ℝ) (h0 : 0 < q) (hq : q ≤ cutoff251) :
    5 ≤ J251 q := by
  rw [← J251_cutoff]
  exact J251_anti h0 (lt_of_le_of_lt hq cutoff251_lt_one)
    cutoff251_pos cutoff251_lt_one hq

/-- Sign of 2s₁²-1-t₁⁶ on 0 < q ≤ q*. -/
theorem part04_sign251 (hc : EulerIdentity251) (q : ℝ)
    (h0 : 0 < q) (hq : q ≤ cutoff251) :
    2*s1 q^2 ≥ 1+t1 q^6 := by
  have h := part04_sign_of_J251 hc q h0 (lt_of_le_of_lt hq cutoff251_lt_one)
    (J251_ge_at_cutoff q h0 hq)
  linarith

/-- (iv) on its exact range 0 < q ≤ q*, conditional on EulerIdentity251. -/
theorem part04_of_le_of_EulerIdentity251 (hc : EulerIdentity251)
    (q : ℝ) (h0 : 0 < q) (hq : q ≤ Real.exp (-Real.pi*Real.sqrt (2/5))) :
    s1 q^2 = part04Rhs (t1 q) := by
  have hq' : q ≤ cutoff251 := hq
  have h1 := lt_of_le_of_lt hq' cutoff251_lt_one
  have hs := part04_sign251 hc q h0 hq'
  exact part04_root_of_sign251 hc q h0 h1 (by linarith)

/-- Entry 2.5.1 (iv) on its numerically determined exact range
`0 < q ≤ exp(-π√(2/5))`. -/
theorem part04_of_le (q : ℝ) (hq0 : 0 < q)
    (hq : q ≤ Real.exp (-Real.pi * Real.sqrt (2 / 5))) :
    s1 q ^ 2 = part04Rhs (t1 q) :=
  part04_of_le_of_EulerIdentity251 eulerIdentity251 q hq0 hq

/-- Entry 2.5.1 (iv) for all sufficiently small `q > 0`. -/
theorem part04_eventually :
    ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0), s1 q ^ 2 = part04Rhs (t1 q) := by
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-Real.pi * Real.sqrt (2 / 5)))] with q hq
  exact part04_of_le q hq.1 hq.2.le

end RNotes.PartI.Chapter02.Entry_2_5_1


