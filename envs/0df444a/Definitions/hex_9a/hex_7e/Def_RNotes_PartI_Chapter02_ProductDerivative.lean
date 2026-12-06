-- Prove2me | Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
-- name    : RNotes_PartI_Chapter02_ProductDerivative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:15:27.389987+00:00
-- url     : https://prove2.me/theorems/9a7ef4f1-c607-5d49-99de-0aff0633c02c
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.ProductDerivative
-- statement:
--   Support module `RNotes.PartI.Chapter02.ProductDerivative` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 40 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.ProductDerivative of the rnote repository at 70aab5fc.

import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Definitions.hex_c2.hex_59.Def_RNotes_PartI_Chapter03_Basic
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Moving-base q-Pochhammer derivatives (Q16905)

For positive natural exponents a,b and |q|<1,
  P(q) = (q^a;q^b)_∞,
  P'(q) = -P(q) ∑' n, (a+bn) q^(a+bn-1)/(1-q^(a+bn)).

The formula is valid at q=0. In particular the exponent 0 at a=1,n=0
must not be removed by an invalid division by q.

This is the moving-base counterpart of Part II Chapter 01
QPochhammerLogDerivative. No continued-fraction or modular identity is
used. The derivative is of the existing qPochhammerInfinity.
-/

namespace RNotes.PartI.Chapter02.ProductDerivative

open RNotes Filter
open scoped Topology BigOperators

noncomputable section

/-- Arithmetic-progression factors, with the moving base made explicit. -/
def movingFactor (a b n : ℕ) (z : ℂ) : ℂ :=
  1 - z ^ (a + b*n)

def movingProduct (a b : ℕ) (z : ℂ) : ℂ :=
  qPochhammerInfinity (z^a) (z^b)

/-- The undivided-by-q form of the derivative summand. -/
def movingLambertTerm (a b : ℕ) (q : ℂ) (n : ℕ) : ℂ :=
  ((a+b*n : ℕ) : ℂ) * q^(a+b*n-1) / (1-q^(a+b*n))

def movingLambertSum (a b : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, movingLambertTerm a b q n

/-- The weighted series naturally appearing in q times the derivative. -/
def weightedLambertTerm (a b : ℕ) (q : ℂ) (n : ℕ) : ℂ :=
  ((a+b*n : ℕ) : ℂ) * q^(a+b*n) / (1-q^(a+b*n))

theorem movingFactor_eq (a b n : ℕ) (z : ℂ) :
    movingFactor a b n z = qPochhammerFactor (z^a) (z^b) n := by
  unfold movingFactor qPochhammerFactor
  rw [pow_add, pow_mul]

theorem movingProduct_eq_tprod (a b : ℕ) (z : ℂ) :
    movingProduct a b z = ∏' n : ℕ, movingFactor a b n z := by
  unfold movingProduct qPochhammerInfinity
  apply tprod_congr
  intro n
  exact (movingFactor_eq a b n z).symm

private theorem movingProduct_eq_fun (a b : ℕ) :
    movingProduct a b = fun z => ∏' n : ℕ, movingFactor a b n z :=
  funext (movingProduct_eq_tprod a b)

private theorem exponent_ge (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    n+1 ≤ a+b*n := by
  have h := Nat.mul_le_mul_right n hb
  rw [one_mul] at h
  omega

private theorem exponent_pos (a b n : ℕ) (ha : 1 ≤ a) :
    0 < a+b*n := by omega

/-- A positive integer power stays inside the disk. -/
private theorem norm_pow_lt_one (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ)
    (hk : 0 < k) : ‖q^k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

/-- A denominator bound uniform in the arithmetic-progression index. -/
theorem movingFactor_norm_lower (a b : ℕ) (ha : 1 ≤ a) {q : ℂ}
    (hq : ‖q‖ < 1) (n : ℕ) :
    1-‖q‖ ≤ ‖movingFactor a b n q‖ := by
  have he : 1 ≤ a+b*n := by omega
  have hp : ‖q‖^(a+b*n) ≤ ‖q‖ := by
    calc
      ‖q‖^(a+b*n) ≤ ‖q‖^1 :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le he
      _ = ‖q‖ := pow_one _
  unfold movingFactor
  calc
    1-‖q‖ ≤ 1-‖q‖^(a+b*n) := sub_le_sub_left hp 1
    _ = ‖(1:ℂ)‖-‖q^(a+b*n)‖ := by rw [norm_one,norm_pow]
    _ ≤ ‖1-q^(a+b*n)‖ := norm_sub_norm_le (1:ℂ) (q^(a+b*n))

theorem movingFactor_ne_zero (a b : ℕ) (ha : 1 ≤ a) {q : ℂ}
    (hq : ‖q‖ < 1) (n : ℕ) :
    movingFactor a b n q ≠ 0 := by
  intro hzero
  have hl := movingFactor_norm_lower a b ha hq n
  rw [hzero,norm_zero] at hl
  linarith

theorem movingProduct_ne_zero (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {q : ℂ} (hq : ‖q‖ < 1) :
    movingProduct a b q ≠ 0 := by
  unfold movingProduct
  apply qPochhammerInfinity_ne_zero (q^a) (q^b)
    (norm_pow_lt_one q hq b (by omega))
  intro n
  rw [← movingFactor_eq a b n q]
  exact movingFactor_ne_zero a b ha hq n

/-! ## Absolute summability of the derivative series -/

/-- Affine polynomial times geometric majorant. The proof includes r=0. -/
private theorem summable_majorant (a b : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ =>
      (1/(1-r))*((a+b*n : ℕ):ℝ)*r^n) := by
  have hg := summable_geometric_of_lt_one hr0 hr
  have hrnorm : ‖r‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hn : Summable (fun n : ℕ => (n:ℝ)*r^n) := by
    simpa only [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hrnorm)
  have hs :=
    ((hg.mul_left (a:ℝ)).add (hn.mul_left (b:ℝ))).mul_left (1/(1-r))
  refine hs.congr ?_
  intro n
  simp only [Nat.cast_add,Nat.cast_mul]
  ring

/-- Pointwise comparison of each Lambert term with the summable majorant. -/
theorem movingLambertTerm_norm_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖movingLambertTerm a b q n‖ ≤
      (1/(1-‖q‖))*((a+b*n : ℕ):ℝ)*‖q‖^n := by
  have hc : 0 < 1-‖q‖ := sub_pos.mpr hq
  have hden : 1-‖q‖ ≤ ‖1-q^(a+b*n)‖ :=
    movingFactor_norm_lower a b ha hq n
  have he : n ≤ a+b*n-1 := by
    have hh := exponent_ge a b n ha hb
    omega
  have hp := pow_le_pow_of_le_one (norm_nonneg q) hq.le he
  have hn : (0:ℝ) ≤ ((a+b*n : ℕ):ℝ) := by positivity
  rw [movingLambertTerm, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (((a+b*n : ℕ):ℝ)*‖q‖^(a+b*n-1))/(1-‖q‖) :=
      div_le_div_of_nonneg_left (by positivity) hc hden
    _ ≤ (((a+b*n : ℕ):ℝ)*‖q‖^n)/(1-‖q‖) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hn) hc.le
    _ = _ := by ring

theorem movingLambertTerm_norm_summable (a b : ℕ) (ha : 1 ≤ a)
    (hb : 1 ≤ b) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖movingLambertTerm a b q n‖) := by
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (movingLambertTerm_norm_le a b ha hb hq)
    (summable_majorant a b (norm_nonneg q) hq)

theorem movingLambertTerm_summable (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (movingLambertTerm a b q) := by
  exact (summable_majorant a b (norm_nonneg q) hq).of_norm_bounded
    (movingLambertTerm_norm_le a b ha hb hq)

/-! ## Locally uniform products on every smaller open disk -/

theorem multipliableLocallyUniformlyOn_movingFactor (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    MultipliableLocallyUniformlyOn (movingFactor a b)
      (Metric.ball (0:ℂ) r) := by
  have hg : Summable (fun n : ℕ => r^n) :=
    summable_geometric_of_lt_one hr0 hr
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ z ∈ Metric.ball (0:ℂ) r,
      ‖-(z^(a+b*n))‖ ≤ r^n := by
    filter_upwards with n
    intro z hz
    have hzlt : ‖z‖ < r := by
      simpa [Metric.mem_ball,dist_zero_right] using hz
    have he : n ≤ a+b*n := (Nat.le_succ n).trans (exponent_ge a b n ha hb)
    rw [norm_neg,norm_pow]
    calc
      ‖z‖^(a+b*n) ≤ r^(a+b*n) :=
        pow_le_pow_left₀ (norm_nonneg z) hzlt.le _
      _ ≤ r^n := pow_le_pow_of_le_one hr0 hr.le he
  have htend := Summable.multipliableLocallyUniformlyOn_nat_one_add
    (f := fun n : ℕ => fun z : ℂ => -(z^(a+b*n)))
    Metric.isOpen_ball hg hbound (fun n => by fun_prop)
  first | exact htend | (have hsimpa_aux := htend; simp only [movingFactor, sub_eq_add_neg] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := htend; simp only [movingFactor, sub_eq_add_neg] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [movingFactor, sub_eq_add_neg] using htend

theorem differentiable_movingFactor (a b n : ℕ) :
    Differentiable ℂ (movingFactor a b n) := by
  unfold movingFactor
  fun_prop

theorem hasDerivAt_movingFactor (a b n : ℕ) (q : ℂ) :
    HasDerivAt (movingFactor a b n)
      (-(((a+b*n : ℕ):ℂ)*q^(a+b*n-1))) q := by
  have h := (hasDerivAt_const q (1:ℂ)).sub (hasDerivAt_pow (a+b*n) q)
  first | exact h | (have hsimpa_aux := h; simp [movingFactor] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [movingFactor] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [movingFactor] using h

theorem logDeriv_movingFactor (a b n : ℕ) (q : ℂ) :
    logDeriv (movingFactor a b n) q = -movingLambertTerm a b q n := by
  rw [logDeriv_apply,(hasDerivAt_movingFactor a b n q).deriv]
  simp only [movingFactor,movingLambertTerm,neg_div]

/-! ## Core moving-base theorem -/

theorem logDeriv_movingProduct (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {q : ℂ} (hq : ‖q‖ < 1) :
    logDeriv (movingProduct a b) q = -movingLambertSum a b q := by
  obtain ⟨r,hqr,hr⟩ := exists_between hq
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hqr.le
  have hmem : q ∈ Metric.ball (0:ℂ) r := by
    simpa [Metric.mem_ball,dist_zero_right] using hqr
  have htend := multipliableLocallyUniformlyOn_movingFactor a b ha hb hr0 hr
  have hm : Summable (fun n : ℕ => logDeriv (movingFactor a b n) q) :=
    (movingLambertTerm_summable a b ha hb hq).neg.congr
      (fun n => (logDeriv_movingFactor a b n q).symm)
  have hnez : (∏' n : ℕ, movingFactor a b n q) ≠ 0 := by
    rw [← movingProduct_eq_tprod a b q]
    exact movingProduct_ne_zero a b ha hb hq
  have hlog := logDeriv_tprod_eq_tsum
    (f := movingFactor a b) (x := q) Metric.isOpen_ball hmem
    (fun n => movingFactor_ne_zero a b ha hq n)
    (fun n => (differentiable_movingFactor a b n).differentiableOn)
    hm htend hnez
  rw [movingProduct_eq_fun a b]
  calc
    _ = ∑' n : ℕ, logDeriv (movingFactor a b n) q := hlog
    _ = -movingLambertSum a b q := by
      simp only [movingLambertSum,logDeriv_movingFactor,tsum_neg]

theorem differentiableAt_movingProduct (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (movingProduct a b) q := by
  obtain ⟨r,hqr,hr⟩ := exists_between hq
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hqr.le
  let s : Set ℂ := Metric.ball 0 r
  have hmem : q ∈ s := by
    simpa [s,Metric.mem_ball,dist_zero_right] using hqr
  have hsOpen : IsOpen s := by simpa [s] using Metric.isOpen_ball
  have htend : MultipliableLocallyUniformlyOn (movingFactor a b) s :=
    multipliableLocallyUniformlyOn_movingFactor a b ha hb hr0 hr
  have hpartial : ∀ᶠ t : Finset ℕ in atTop, DifferentiableOn ℂ
      (fun w : ℂ => ∏ n ∈ t, movingFactor a b n w) s := by
    filter_upwards with t
    exact DifferentiableOn.fun_finset_prod
      (fun n _ => (differentiable_movingFactor a b n).differentiableOn)
  have hd : DifferentiableOn ℂ (fun w : ℂ =>
      ∏' n : ℕ, movingFactor a b n w) s :=
    htend.hasProdLocallyUniformlyOn.differentiableOn hpartial hsOpen
  rw [movingProduct_eq_fun a b]
  exact hd.differentiableAt (hsOpen.mem_nhds hmem)

/-- Main theorem, using the convenient local names. -/
theorem hasDerivAt_movingProduct (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (movingProduct a b)
      (-movingProduct a b q * movingLambertSum a b q) q := by
  have hd := differentiableAt_movingProduct a b ha hb hq
  have hp := movingProduct_ne_zero a b ha hb hq
  have hl := logDeriv_movingProduct a b ha hb hq
  rw [logDeriv_apply] at hl
  have he := (div_eq_iff hp).mp hl
  have hderiv : deriv (movingProduct a b) q =
      -movingProduct a b q * movingLambertSum a b q := by
    calc
      _ = (-movingLambertSum a b q)*movingProduct a b q := he
      _ = _ := by ring
  rw [← hderiv]
  exact hd.hasDerivAt

/-- Public source-facing signature, stated literally with the existing
qPochhammerInfinity and a natural arithmetic-progression exponent. -/
theorem hasDerivAt_qPochhammerInfinity_moving (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun z : ℂ => qPochhammerInfinity (z^a) (z^b))
      (-qPochhammerInfinity (q^a) (q^b) *
        ∑' n : ℕ, ((a+b*n : ℕ):ℂ)*q^(a+b*n-1)/(1-q^(a+b*n))) q := by
  exact hasDerivAt_movingProduct a b ha hb hq

/-! ## Multiply by q without division by q -/

theorem mul_movingLambertTerm (a b : ℕ) (ha : 1 ≤ a) (q : ℂ) (n : ℕ) :
    q * movingLambertTerm a b q n = weightedLambertTerm a b q n := by
  have he : a+b*n-1+1 = a+b*n := by omega
  unfold movingLambertTerm weightedLambertTerm
  calc
    _ = ((a+b*n : ℕ):ℂ)*(q^(a+b*n-1)*q)/(1-q^(a+b*n)) := by ring
    _ = _ := by rw [← pow_succ,he]

theorem weightedLambertTerm_summable (a b : ℕ) (ha : 1 ≤ a)
    (hb : 1 ≤ b) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (weightedLambertTerm a b q) :=
  ((movingLambertTerm_summable a b ha hb hq).mul_left q).congr
    (fun n => mul_movingLambertTerm a b ha q n)

theorem mul_movingLambertSum (a b : ℕ) (ha : 1 ≤ a) (q : ℂ) :
    q*movingLambertSum a b q = ∑' n : ℕ, weightedLambertTerm a b q n := by
  rw [movingLambertSum,← tsum_mul_left]
  exact tsum_congr (fun n => mul_movingLambertTerm a b ha q n)

/-! ## Specializations for Chapter 03 -/

theorem hasDerivAt_residue_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (movingProduct 1 5) (-movingProduct 1 5 q*movingLambertSum 1 5 q) q :=
  hasDerivAt_movingProduct 1 5 (by decide) (by decide) hq

theorem hasDerivAt_residue_two {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (movingProduct 2 5) (-movingProduct 2 5 q*movingLambertSum 2 5 q) q :=
  hasDerivAt_movingProduct 2 5 (by decide) (by decide) hq

theorem hasDerivAt_residue_three {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (movingProduct 3 5) (-movingProduct 3 5 q*movingLambertSum 3 5 q) q :=
  hasDerivAt_movingProduct 3 5 (by decide) (by decide) hq

theorem hasDerivAt_residue_four {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (movingProduct 4 5) (-movingProduct 4 5 q*movingLambertSum 4 5 q) q :=
  hasDerivAt_movingProduct 4 5 (by decide) (by decide) hq

/-- Euler function using Chapter03's existing fm abbreviation. -/
theorem hasDerivAt_fm {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt PartI.Chapter03.fm
      (-PartI.Chapter03.fm q *
        ∑' n : ℕ, ((n+1:ℕ):ℂ)*q^n/(1-q^(n+1))) q := by
  have h := hasDerivAt_movingProduct 1 1 (by decide) (by decide) hq
  have hfun : movingProduct 1 1 = PartI.Chapter03.fm := by
    funext z
    simp only [movingProduct, PartI.Chapter03.fm, pow_one]
  rw [hfun] at h
  simpa [movingLambertSum,movingLambertTerm, Nat.add_comm] using h

/-- The useful zero-safe Euler logarithmic derivative in source notation. -/
theorem mul_deriv_fm {q : ℂ} (hq : ‖q‖ < 1) :
    q*deriv PartI.Chapter03.fm q =
      -PartI.Chapter03.fm q*PartI.Chapter03.lambert q := by
  have h := hasDerivAt_movingProduct 1 1 (by decide) (by decide) hq
  have hD : deriv PartI.Chapter03.fm q =
      -PartI.Chapter03.fm q*movingLambertSum 1 1 q := by
    have hfun : movingProduct 1 1 = PartI.Chapter03.fm := by
      funext z
      simp only [movingProduct, PartI.Chapter03.fm, pow_one]
    rw [hfun] at h
    exact h.deriv
  have hL : q*movingLambertSum 1 1 q = PartI.Chapter03.lambert q := by
    simpa [weightedLambertTerm,PartI.Chapter03.lambert,Nat.add_comm] using
      mul_movingLambertSum 1 1 (by decide) q
  rw [hD,← hL]
  ring

/-- The product model of C, not a new definition of the actual CF limit. -/
def Cproduct (q : ℂ) : ℂ :=
  (movingProduct 2 5 q * movingProduct 3 5 q) /
    (movingProduct 1 5 q * movingProduct 4 5 q)

theorem hasDerivAt_Cproduct {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt Cproduct
      (Cproduct q *
        (movingLambertSum 1 5 q + movingLambertSum 4 5 q -
         movingLambertSum 2 5 q - movingLambertSum 3 5 q)) q := by
  have h1 := hasDerivAt_residue_one hq
  have h2 := hasDerivAt_residue_two hq
  have h3 := hasDerivAt_residue_three hq
  have h4 := hasDerivAt_residue_four hq
  have hn1 := movingProduct_ne_zero 1 5 (by decide) (by decide) hq
  have hn4 := movingProduct_ne_zero 4 5 (by decide) (by decide) hq
  have h := (h2.mul h3).div (h1.mul h4) (mul_ne_zero hn1 hn4)
  unfold Cproduct
  convert h using 1 <;> (try rfl) <;> (try simp only [Pi.mul_apply]) <;>
    field_simp [hn1,hn4] <;> ring

/-! ## Origin checks: the first summand is not lost at q=0 -/

theorem movingProduct_zero (a b : ℕ) (ha : 1 ≤ a) :
    movingProduct a b 0 = 1 := by
  rw [movingProduct_eq_tprod]
  have he : (fun n : ℕ => movingFactor a b n 0) = fun _ => (1:ℂ) := by
    funext n
    have hn : a+b*n ≠ 0 := by omega
    simp [movingFactor,zero_pow hn]
  rw [he]
  simp

theorem movingLambertSum_zero (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    movingLambertSum a b 0 = if a=1 then 1 else 0 := by
  unfold movingLambertSum
  rw [tsum_eq_single 0]
  · by_cases hh : a=1
    · subst a
      simp [movingLambertTerm]
    · have ha0 : a ≠ 0 := by omega
      have he : a-1 ≠ 0 := by omega
      simp [movingLambertTerm,hh,zero_pow ha0,zero_pow he]
  · intro n hn
    have hh := exponent_ge a b n ha hb
    have he : a+b*n-1 ≠ 0 := by omega
    simp [movingLambertTerm,zero_pow he]

theorem hasDerivAt_movingProduct_zero (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    HasDerivAt (movingProduct a b) (if a=1 then (-1:ℂ) else 0) 0 := by
  have h := hasDerivAt_movingProduct a b ha hb (q := 0) (by simp)
  rw [movingProduct_zero a b ha,movingLambertSum_zero a b ha hb] at h
  by_cases he : a = 1 <;> simpa [he] using h

end

end RNotes.PartI.Chapter02.ProductDerivative


