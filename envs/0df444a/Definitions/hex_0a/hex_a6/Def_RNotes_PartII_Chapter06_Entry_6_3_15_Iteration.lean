-- Prove2me | Definitions.hex_0a.hex_a6.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Iteration
-- name    : RNotes_PartII_Chapter06_Entry_6_3_15_Iteration
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:47:10.742239+00:00
-- url     : https://prove2.me/theorems/0aa69ce5-206e-5d63-8bec-1f995771e8ff
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_15_Iteration
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_15_Iteration` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_15_Iteration of the rnote repository at 968ff9e5.

import Definitions.hex_50.hex_7f.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Analytic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! # Finite parameter iteration behind Entry 6.3.15
The parameter advances by q-squared. The cubic Gaussian weights turn the
forcing product into the first theta row and the boundary correction into
the second. The moving-parameter remainder is kept explicitly.
-/
namespace RNotes.PartII.Chapter06.Entry_6_3_15_Iteration
open RNotes Entry_6_3_15_Analytic
open Entry_6_6_1_Certificate (thetaProduct)
open scoped BigOperators

/-- The first parameterized partial-theta row, before cube-root averaging. -/
noncomputable def phiTerm (a q : ℂ) (n : ℕ) :=
  a^(2*n)*q^(2*n^2+n)*(1-a*q^(2*n+1))

/-- The cubic correction row, before cube-root averaging. -/
noncomputable def psiTerm (a q : ℂ) (n : ℕ) :=
  a^(3*n)*q^(3*n^2+2*n)*(1-a*q^(2*n+1))

/-- The positive cubic Gaussian product of the first n recurrence coefficients. -/
noncomputable def weight (a q : ℂ) (n : ℕ) := a^(3*n)*q^(3*n^2)

/-- Successive orbit weights match the cubic coefficient in the recurrence. -/
theorem weight_succ (a q : ℂ) (n : ℕ) :
    weight a q (n+1)=weight a q n*(a*q^(2*n))^3*q^3 := by
  unfold weight
  rw [show 3*(n+1)=3*n+3 by omega,show 3*(n+1)^2=3*n^2+6*n+3 by ring]
  simp only [pow_add,mul_pow,← pow_mul]
  ring

/-- Product transport changes the cubic weight into the first row's quadratic monomial. -/
theorem weight_mul_thetaProduct (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    weight a q n*thetaProduct (a*q^(2*n)) (q^2)=
      thetaProduct a (q^2)*(a^(2*n)*q^(2*n^2+n)) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have hs := thetaProduct_shift (a*q^(2*n)) q (mul_ne_zero ha (pow_ne_zero _ hq0)) hq hq0
    have he : a*q^(2*(n+1))=(a*q^(2*n))*q^2 := by
      rw [show 2*(n+1)=2*n+2 by omega,pow_add]
      ring
    rw [weight_succ,he]
    calc
      _ = (a*q^(2*n))^2*q^3*weight a q n*
        ((a*q^(2*n))*thetaProduct ((a*q^(2*n))*q^2) (q^2)) := by ring
      _ = (a*q^(2*n))^2*q^3*(weight a q n*thetaProduct (a*q^(2*n)) (q^2)) := by rw [hs]; ring
      _ = _ := by
        rw [ih,show 2*(n+1)=2*n+2 by omega,show 2*(n+1)^2+(n+1)=(2*n^2+n)+(4*n+3) by ring]
        simp only [pow_add,mul_pow,← pow_mul]
        ring

/-- The complete product forcing term is the first partial-theta summand. -/
theorem weight_first (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    weight a q n*(1-(a*q^(2*n))*q)*thetaProduct (a*q^(2*n)) (q^2)=
      thetaProduct a (q^2)*phiTerm a q n := by
  calc
    _ = (1-(a*q^(2*n))*q)*(weight a q n*thetaProduct (a*q^(2*n)) (q^2)) := by ring
    _ = _ := by rw [weight_mul_thetaProduct a q ha hq hq0]; unfold phiTerm; rw [pow_succ]; ring

/-- The boundary correction is exactly the second row with its outside a factor. -/
theorem weight_second (a q : ℂ) (n : ℕ) :
    weight a q n*(1-(a*q^(2*n))*q)*(a*q^(2*n))*oddProduct q=
      a*oddProduct q*psiTerm a q n := by
  unfold weight psiTerm
  rw [pow_add,pow_succ]
  ring

/-- Exact finite iteration retains the shifted actual series as a remainder. -/
theorem finite_iteration (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    continuedSeries a q=thetaProduct a (q^2)*(∑ n ∈ Finset.range N,phiTerm a q n)-
      a*oddProduct q*(∑ n ∈ Finset.range N,psiTerm a q n)+
      weight a q N*continuedSeries (a*q^(2*N)) q := by
  induction N with
  | zero => simp [weight]
  | succ N ih =>
    have hr := continuedSeries_recurrence (a*q^(2*N)) q (mul_ne_zero ha (pow_ne_zero _ hq0)) hq hq0
    have hf := weight_first a q ha hq hq0 N
    have hs := weight_second a q N
    have he : a*q^(2*(N+1))=(a*q^(2*N))*q^2 := by
      rw [show 2*(N+1)=2*N+2 by omega,pow_add]
      ring
    rw [Finset.sum_range_succ,Finset.sum_range_succ,weight_succ,he]
    linear_combination ih+weight a q N*hr+hf-hs

end RNotes.PartII.Chapter06.Entry_6_3_15_Iteration


