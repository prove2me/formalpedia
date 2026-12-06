-- Prove2me | Definitions.hex_96.hex_56.Def_RNotes_PartI_Chapter02_SpecialValueReduction
-- name    : RNotes_PartI_Chapter02_SpecialValueReduction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T01:40:58.379518+00:00
-- url     : https://prove2.me/theorems/9656f8ce-47a3-59f2-9404-789910680ad0
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.SpecialValueReduction
-- statement:
--   Support module `RNotes.PartI.Chapter02.SpecialValueReduction` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.SpecialValueReduction of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Special value reduction machinery for Entries 2.4.2--2.4.4

This file provides the elementary convergence and algebraic reduction for
special values of the Rogers--Ramanujan continued fraction at nomes
q = exp(-π√(m/5)) for m ≥ 5.

The key components:
1. Convergence of srApprox for small q (q ≤ 1/8)
2. The P(q) and A(q) product expressions
3. The signed RR fifth-power identity as a conditional premise
4. Reduction from the product evaluation to the special value
-/

namespace RNotes.PartI.Chapter02.SpecialValueReduction

open Filter RNotes.PartI.Chapter02

/-- Uniform contraction zone: |(-q)^(k+1)| ≤ 1/8 for q ≤ 1/8. -/
lemma abs_neg_pow_succ_le (q : ℝ) (hq0 : 0 ≤ q)
    (hq : q ≤ 1/8) (k : ℕ) :
    |(-q) ^ (k + 1)| ≤ (1 : ℝ)/8 := by
  rw [abs_pow, abs_neg, abs_of_nonneg hq0, pow_succ]
  calc
    q ^ k * q ≤ 1 * q :=
      mul_le_mul_of_nonneg_right
        (pow_le_one₀ hq0 (by linarith)) hq0
    _ ≤ 1/8 := by simpa using hq

/-- Tail bounds for the CF at z = -q when q ≤ 1/8. -/
lemma tail_bounds (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1/8) :
    ∀ n k : ℕ, (1 : ℝ)/2 ≤ cfTail (-q) n k ∧
      cfTail (-q) n k ≤ 3/2 := by
  intro n
  induction n with
  | zero =>
    intro k
    norm_num [cfTail]
  | succ n ih =>
    intro k
    obtain ⟨hlo, hhi⟩ := ih (k+1)
    have hd : 0 < cfTail (-q) n (k+1) := by linarith
    have hratio : |(-q) ^ (k+1) / cfTail (-q) n (k+1)| ≤
        (1 : ℝ)/4 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      linarith [abs_neg_pow_succ_le q hq0 hq k]
    obtain ⟨hminus, hplus⟩ := abs_le.mp hratio
    change (1 : ℝ)/2 ≤
        1 + (-q) ^ (k+1) / cfTail (-q) n (k+1) ∧
        1 + (-q) ^ (k+1) / cfTail (-q) n (k+1) ≤ 3/2
    constructor <;> linarith

/-- Geometric decay of tail differences for q ≤ 1/8. -/
lemma tail_step (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1/8) :
    ∀ n k : ℕ, |cfTail (-q) (n+1) k - cfTail (-q) n k| ≤
      (1 : ℝ)/2 * ((1 : ℝ)/2)^n := by
  intro n
  induction n with
  | zero =>
    intro k
    change |1 + (-q) ^ (k+1) / 1 - 1| ≤
      (1 : ℝ)/2 * ((1 : ℝ)/2)^0
    rw [show 1 + (-q) ^ (k+1) / 1 - 1 =
      (-q) ^ (k+1) by ring]
    exact (abs_neg_pow_succ_le q hq0 hq k).trans (by norm_num)
  | succ n ih =>
    intro k
    let A : ℝ := cfTail (-q) n (k+1)
    let B : ℝ := cfTail (-q) (n+1) (k+1)
    let p : ℝ := (-q) ^ (k+1)
    have hA : (1 : ℝ)/2 ≤ A := (tail_bounds q hq0 hq n (k+1)).1
    have hB : (1 : ℝ)/2 ≤ B := (tail_bounds q hq0 hq (n+1) (k+1)).1
    have hA0 : 0 < A := by linarith
    have hB0 : 0 < B := by linarith
    have hAB : (1 : ℝ)/4 ≤ A*B := by
      calc
        (1 : ℝ)/4 = (1/2 : ℝ)*(1/2 : ℝ) := by norm_num
        _ ≤ A*B := mul_le_mul hA hB (by norm_num) hA0.le
    have hp : |p| ≤ (1 : ℝ)/8 := abs_neg_pow_succ_le q hq0 hq k
    have hdiff : |B-A| ≤ (1 : ℝ)/2*((1/2 : ℝ)^n) := ih (k+1)
    change |(1+p/B)-(1+p/A)| ≤ (1 : ℝ)/2*((1/2 : ℝ)^(n+1))
    have hid : (1+p/B)-(1+p/A) = p*(A-B)/(A*B) := by
      field_simp [hA0.ne', hB0.ne'] <;> ring
    rw [hid, abs_div, abs_mul, abs_sub_comm A B, abs_of_pos (mul_pos hA0 hB0)]
    apply (div_le_iff₀ (mul_pos hA0 hB0)).2
    calc
      |p| * |B-A| ≤ (1/8 : ℝ)*(1/2*((1/2 : ℝ)^n)) :=
        mul_le_mul hp hdiff (abs_nonneg _) (by norm_num)
      _ = (1/2 : ℝ)*((1/2 : ℝ)^(n+1))*(1/4) := by
        rw [pow_succ]
        ring
      _ ≤ (1/2 : ℝ)*((1/2 : ℝ)^(n+1))*(A*B) :=
        mul_le_mul_of_nonneg_left hAB (by positivity)

/-- Convergence and positivity of S(q) for small q. -/
theorem srApprox_tendsto_pos_small (q : ℝ) (hq0 : 0 < q)
    (hq : q ≤ 1/8) :
    Tendsto (srApprox q) atTop (nhds (S q)) ∧ 0 < S q := by
  have hC : CauchySeq (fun n : ℕ => cfTail (-q) n 0) := by
    refine cauchySeq_of_le_geometric (1/2) (1/2) (by norm_num) (fun n => ?_)
    rw [dist_eq_norm, norm_sub_rev, Real.norm_eq_abs]
    exact tail_step q hq0.le hq n 0
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  have hLlo : (1 : ℝ)/2 ≤ L :=
    ge_of_tendsto' hL (fun n => (tail_bounds q hq0.le hq n 0).1)
  have hLpos : 0 < L := by linarith
  have ht : Tendsto (srApprox q) atTop
      (nhds (q ^ ((1 : ℝ)/5) / L)) := by
    unfold srApprox
    exact tendsto_const_nhds.div hL hLpos.ne'
  rw [S_eq_of_tendsto ht]
  exact ⟨ht, div_pos (Real.rpow_pos_of_pos hq0 _) hLpos⟩

/-- All nomes exp(-π√(m/5)) for m ≥ 5 lie in the convergence zone. -/
lemma nome_small (m : ℝ) (hm : 5 ≤ m) :
    0 < Real.exp (-Real.pi * Real.sqrt (m/5)) ∧
      Real.exp (-Real.pi * Real.sqrt (m/5)) ≤ 1/8 := by
  have hs0 := Real.sqrt_nonneg (m/5)
  have hs2 := Real.sq_sqrt (show 0 ≤ m/5 by linarith)
  have hs1 : 1 ≤ Real.sqrt (m/5) := by
    by_contra! h
    have hmul := mul_pos (show 0 < 1 - Real.sqrt (m/5) by linarith)
      (show 0 < 1 + Real.sqrt (m/5) by linarith)
    nlinarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have ht : 3 ≤ Real.pi * Real.sqrt (m/5) := by
    calc
      (3 : ℝ) ≤ Real.pi := hpi.le
      _ = Real.pi * 1 := by ring
      _ ≤ Real.pi * Real.sqrt (m/5) :=
        mul_le_mul_of_nonneg_left hs1 Real.pi_pos.le
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    calc
      (8 : ℝ) = 2*2*2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by gcongr
      _ = Real.exp 3 := by
        rw [← Real.exp_add, ← Real.exp_add]
        norm_num
  have he : (8 : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (m/5)) :=
    he3.trans (Real.exp_le_exp.mpr ht)
  constructor
  · exact Real.exp_pos _
  · rw [neg_mul, Real.exp_neg, inv_eq_one_div,
        div_le_iff₀ (Real.exp_pos _)]
    linarith

/-- The product P(q) = f(q)^6 / (q * f(q^5)^6). -/
noncomputable def P (q : ℝ) : ℝ :=
  f q ^ 6 / (q * f (q ^ 5) ^ 6)

/-- The product A(q) = f(q)^2 / (q^(1/3) * f(q^5)^2). -/
noncomputable def A (q : ℝ) : ℝ :=
  f q ^ 2 / (q ^ ((1 : ℝ)/3) * f (q ^ 5) ^ 2)

/-- Positivity of f(q) = (-q;-q)_∞ for 0 < q < 1. -/
lemma f_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : 0 < f q := by
  have h : |(-q)| < 1 := by
    simpa [abs_neg, abs_of_pos hq0] using hq1
  exact qPochR_pos (-q) (-q) h h

/-- Positivity of P(q) for 0 < q < 1. -/
lemma P_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : 0 < P q := by
  have h5 : q^5 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hf := f_pos q hq0 hq1
  have hf5 := f_pos (q^5) (pow_pos hq0 _) h5
  unfold P
  positivity

/-- Positivity of A(q) for 0 < q < 1. -/
lemma A_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : 0 < A q := by
  have h5 : q^5 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hf := f_pos q hq0 hq1
  have hf5 := f_pos (q^5) (pow_pos hq0 _) h5
  unfold A
  positivity

/-- The cube relation: A(q)^3 = P(q). -/
lemma A_cube (q : ℝ) (hq0 : 0 < q) : A q ^ 3 = P q := by
  have hqpow : (q ^ ((1 : ℝ)/3)) ^ 3 = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  unfold A P
  rw [div_pow, mul_pow, hqpow]
  ring

/-- Unique positive root of x² + 2cx = 1. -/
lemma positive_root (c x : ℝ) (hx : 0 < x)
    (h : x^2 + 2*c*x = 1) :
    x = Real.sqrt (c^2+1)-c := by
  let r : ℝ := Real.sqrt (c^2+1)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = c^2+1 :=
    Real.sq_sqrt (by positivity)
  have hplus : 0 < r+c := by
    by_contra! hn
    have hm := mul_nonneg
      (show 0 ≤ -c-r by linarith)
      (show 0 ≤ -c+r by linarith)
    nlinarith
  have hf : (x-(r-c))*(x+r+c)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with h₁ | h₂
  · change x = r-c
    linarith
  · linarith

/-- Unique positive root of 1/x - x = 2d. -/
lemma positive_root_of_inv_sub (d x : ℝ) (hx : 0 < x)
    (h : 1/x - x = 2*d) :
    x = Real.sqrt (d^2+1) - d := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hp : x^2 + 2*d*x = 1 := by
    field_simp [hx0] at h
    nlinarith only [h]
  have hd : 0 ≤ d^2+1 := by positivity
  have hs := Real.sq_sqrt hd
  have hs0 := Real.sqrt_nonneg (d^2+1)
  have hpos : 0 < x+d := by
    by_contra! hn
    have hneg : x+2*d ≤ 0 := by linarith
    have hmul := mul_nonpos_of_nonneg_of_nonpos hx.le hneg
    nlinarith only [hp,hmul]
  have he : (x+d)^2 = (Real.sqrt (d^2+1))^2 := by
    nlinarith only [hp,hs]
  have hf : (x+d-Real.sqrt (d^2+1))*(x+d+Real.sqrt (d^2+1))=0 := by
    linear_combination he
  have hn : x+d+Real.sqrt (d^2+1) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg hpos hs0)
  have hh := (mul_eq_zero.mp hf).resolve_right hn
  linarith

/-- Unique positive root of y² - 2uy - 1 = 0. -/
lemma positive_quad_root (u y : ℝ) (hy : 0 < y)
    (h : y^2 - 2*u*y - 1 = 0) :
    y = u + Real.sqrt (u^2 + 1) := by
  have hrad : 0 ≤ u^2 + 1 := by positivity
  have hw : 0 ≤ Real.sqrt (u^2 + 1) := Real.sqrt_nonneg _
  have hw2 := Real.sq_sqrt hrad
  have hp : 0 < y + Real.sqrt (u^2 + 1) - u := by
    have hu : u < Real.sqrt (u^2 + 1) := by
      by_contra! hle
      have hu0 : 0 ≤ u := hw.trans hle
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hu0 hw)]
    linarith
  have hz : (y - u - Real.sqrt (u^2 + 1)) *
      (y - u + Real.sqrt (u^2 + 1)) = 0 := by
    nlinarith [hw2]
  rcases mul_eq_zero.mp hz with hz | hz
  · linarith
  · linarith

/-- Nonnegativity of (5√5 - 11)/2, used in Entry 2.4.1. -/
lemma c0_nonneg : 0 ≤ (5 * Real.sqrt 5 - 11) / 2 := by
  have hs : 0 ≤ Real.sqrt (5 : ℝ) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (5 : ℝ)) ^ 2 = 5 :=
    Real.sq_sqrt (by norm_num)
  nlinarith

/-- The signed Rogers--Ramanujan fifth-power identity at q. -/
def SignedRRAt (q : ℝ) : Prop :=
  1 / S q ^ 5 - S q ^ 5 = P q - 11

/-- Reduction from product evaluation to special value. -/
theorem entry_from_product (q c : ℝ) (hq0 : 0 < q)
    (hq : q ≤ 1/8) (hRR : SignedRRAt q) (hCM : P q = 2*c+11) :
    ∃ s : ℝ, Tendsto (srApprox q) atTop (nhds s) ∧
      s^5 = Real.sqrt (c^2+1)-c := by
  obtain ⟨ht, hs⟩ := srApprox_tendsto_pos_small q hq0 hq
  have hx : 0 < S q ^ 5 := pow_pos hs _
  unfold SignedRRAt at hRR
  rw [hCM] at hRR
  have hdiv : 1 / S q ^ 5 = S q ^ 5 + 2*c := by linarith
  have hmul := (div_eq_iff hx.ne').mp hdiv
  have hquad : (S q ^ 5)^2 + 2*c*(S q ^ 5) = 1 := by
    nlinarith only [hmul]
  exact ⟨S q, ht, positive_root c (S q ^ 5) hx hquad⟩

/-! ## RR residue ratio and related definitions -/

/-- The RR residue ratio: (x;x^5)_∞ (x^4;x^5)_∞ / ((x^2;x^5)_∞ (x^3;x^5)_∞). -/
noncomputable def rrResidueRatio (x : ℝ) : ℝ :=
  (qPochR x (x ^ 5) * qPochR (x ^ 4) (x ^ 5)) /
    (qPochR (x ^ 2) (x ^ 5) * qPochR (x ^ 3) (x ^ 5))

/-- The signed RR product: q^(1/5) * rrResidueRatio(-q). -/
noncomputable def srProduct (q : ℝ) : ℝ :=
  q ^ ((1 : ℝ) / 5) * rrResidueRatio (-q)

/-- The fifth invariant: f(q)^6 / (q * f(q^5)^6). -/
noncomputable def fifthInvariant (q : ℝ) : ℝ :=
  f q ^ 6 / (q * f (q ^ 5) ^ 6)

end RNotes.PartI.Chapter02.SpecialValueReduction


