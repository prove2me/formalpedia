-- Prove2me | solution 1 for DirichletTransform.carlsonAssociatedRecurrenceCoeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:11.843723+00:00
-- url     : https://prove2.me/submissions/848ca193-0520-4dd5-b649-cb693aebb488

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nonempty ι]
    {a a' : ℂ} (b z : ι → ℂ) (ha : a ≠ 0) (ha' : a' ≠ Fintype.card ι) :
    carlsonAssociatedRecurrenceCoeff 0 a a' b z =
      (ascPochhammer ℂ (Fintype.card ι - 1)).eval (a' - Fintype.card ι + 1) := by
  have hcard : Fintype.card ι = (Fintype.card ι - 1) + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  have hp : (ascPochhammer ℂ (Fintype.card ι)).eval (a' - Fintype.card ι) =
      (a' - Fintype.card ι) *
        (ascPochhammer ℂ (Fintype.card ι - 1)).eval (a' - Fintype.card ι + 1) := by
    have h := congrArg (Polynomial.eval (a' - Fintype.card ι))
      (ascPochhammer_succ_left ℂ (Fintype.card ι - 1))
    simpa only [← hcard, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one] using h
  simp only [carlsonAssociatedRecurrenceCoeff, Nat.sub_zero, ascPochhammer_zero,
    Polynomial.eval_one, one_mul, Nat.cast_zero, add_zero, carlsonElementarySymmetric,
    MvPolynomial.esymm_zero, MvPolynomial.pderiv_one, map_zero, mul_zero,
    Finset.sum_const_zero, sub_zero, hp]
  simp only [map_one, mul_one]
  field_simp
end DirichletTransform
