-- Prove2me | Definitions.hex_bf.hex_06.Def_RNotes_PartII_Chapter06_Entry_6_3_11_Iteration
-- name    : RNotes_PartII_Chapter06_Entry_6_3_11_Iteration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:45:34.530997+00:00
-- url     : https://prove2.me/theorems/bf060658-2660-564f-942f-445365877300
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_11_Iteration
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_11_Iteration` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_11_Iteration of the rnote repository at 968ff9e5.

import Definitions.hex_87.hex_2e.Def_RNotes_PartII_Chapter06_Entry_6_3_11_Analytic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Finite parameter iteration for Entry 6.3.11

The multiplied product shift converts the recurrence weights into the exact
triangular source coefficients. No product is cancelled, including at the
exceptional parameters reached by shifting an initially regular argument.
-/
namespace RNotes.PartII.Chapter06.Entry_6_3_11_Iteration
open RNotes Entry_6_3_11_Certificate Entry_6_3_11_Analytic
open Entry_6_6_1_Certificate (leftTail rightTail thetaProduct)
open scoped BigOperators

/-- Extracting one tail factor on each side proves the forcing-product
transport while retaining both potentially zero linear factors. -/
theorem thetaProduct_shift (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) : a*thetaProduct (a*q) q = thetaProduct a q := by
  have hp (b : ℂ) : thetaProduct b q = (1+b)*leftTail b q 0*rightTail b q 0 := by
    simp [thetaProduct,leftTail,rightTail]
  rw [hp,hp,leftTail_parameter_shift,rightTail_parameter_shift a q ha hq hq0,
    Entry_6_6_1_Certificate.leftTail_split a q hq 0]
  simp only [pow_zero,zero_add,pow_one,one_div]
  field_simp [ha]
  ring

/-- The signed square-Gaussian recurrence weight. -/
noncomputable def weight (a q : ℂ) (n : ℕ) : ℂ := (-1 : ℂ)^n*a^(2*n)*q^(n^2)

/-- Successive weights cancel the shifted left-series contributions. -/
theorem weight_succ (a q : ℂ) (n : ℕ) :
    weight a q (n+1) = -weight a q n*(a*q^n)^2*q := by
  unfold weight
  rw [show 2*(n+1)=2*n+2 by omega,show (n+1)^2=n^2+2*n+1 by ring]
  simp only [pow_add,mul_pow,← pow_mul]
  ring

/-- The triangular source exponent increments by `n+1`. -/
theorem thetaTerm_succ (a q : ℂ) (n : ℕ) :
    Entry_6_3_11.thetaTerm a q (n+1) = -(a*q^n)*q*Entry_6_3_11.thetaTerm a q n := by
  have he : (n+1)*(n+1+1)/2 = n*(n+1)/2+(n+1) := by
    rw [forward_triangular_eq_choose_add, forward_triangular_eq_choose_add, choose_two_succ]
  unfold Entry_6_3_11.thetaTerm
  rw [he]
  simp only [pow_add,pow_succ]
  ring

/-- The forcing-product transport turns the square weights into the first
printed theta coefficients by finite induction. -/
theorem weight_mul_thetaProduct (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    weight a q n*thetaProduct (a*q^n) q = thetaProduct a q*Entry_6_3_11.thetaTerm a q n := by
  induction n with
  | zero => simp [weight,Entry_6_3_11.thetaTerm]
  | succ n ih =>
    have hs := thetaProduct_shift (a*q^n) q (mul_ne_zero ha (pow_ne_zero _ hq0)) hq hq0
    have harg : a*q^(n+1) = (a*q^n)*q := by rw [pow_succ]; ring
    rw [weight_succ,harg,thetaTerm_succ]
    calc
      _ = -(a*q^n)*q*weight a q n*((a*q^n)*thetaProduct ((a*q^n)*q) q) := by ring
      _ = -(a*q^n)*q*(weight a q n*thetaProduct (a*q^n) q) := by rw [hs]; ring
      _ = _ := by rw [ih]; ring

/-- The inhomogeneous recurrence term gives precisely the source's even
parameter power and quadratic exponent. -/
theorem weight_mul_correction (a q : ℂ) (n : ℕ) :
    weight a q n*(a*q^n)*oddProduct q = a*oddProduct q*Entry_6_3_11.quadraticTerm a q n := by
  unfold weight Entry_6_3_11.quadraticTerm
  rw [show n*(n+1)=n^2+n by ring,pow_add]
  ring

/-- The exact finite iteration, retaining the actual moving-parameter
remainder whose growth is controlled separately. -/
theorem finite_iteration (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    continuedLeftSeries a q =
      thetaProduct a q*(∑ j ∈ Finset.range N,Entry_6_3_11.thetaTerm a q j) -
      a*oddProduct q*(∑ j ∈ Finset.range N,Entry_6_3_11.quadraticTerm a q j) +
      weight a q N*continuedLeftSeries (a*q^N) q := by
  induction N with
  | zero => simp [weight]
  | succ N ih =>
    have hr := continuedLeftSeries_recurrence (a*q^N) q (mul_ne_zero ha (pow_ne_zero _ hq0)) hq hq0
    have ht := weight_mul_thetaProduct a q ha hq hq0 N
    have hc := weight_mul_correction a q N
    have harg : a*q^(N+1) = (a*q^N)*q := by rw [pow_succ]; ring
    rw [Finset.sum_range_succ,Finset.sum_range_succ,weight_succ,harg]
    linear_combination ih + weight a q N*hr + ht - hc

end RNotes.PartII.Chapter06.Entry_6_3_11_Iteration


