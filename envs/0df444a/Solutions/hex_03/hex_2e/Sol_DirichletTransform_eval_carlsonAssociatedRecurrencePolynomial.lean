-- Prove2me | solution 1 for DirichletTransform.eval_carlsonAssociatedRecurrencePolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:49.691547+00:00
-- url     : https://prove2.me/submissions/a94872fe-6985-46e4-9dd1-9c36681eaad8

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Theorems.hex_84.hex_11.Thm_DirichletTransform_carlsonElementarySymmetric_card
public import Theorems.hex_1c.hex_7a.Thm_DirichletTransform_carlsonAssociatedRecurrenceCoeff_card
public import Theorems.hex_0b.hex_29.Thm_DirichletTransform_carlsonAssociatedRecurrenceCoeff_zero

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
    {n : ℕ} (hn : n ≤ Fintype.card ι) {a a' : ℂ} {b z : ι → ℂ}
    (hsum : a + a' = ∑ i, b i) (ha : a ≠ 0) (ha' : a' ≠ Fintype.card ι) :
    (carlsonAssociatedRecurrencePolynomial n a a' b).eval z =
      carlsonAssociatedRecurrenceCoeff n a a' b z := by
  by_cases hn0 : n = 0
  · subst n
    simp [carlsonAssociatedRecurrencePolynomial,
      carlsonAssociatedRecurrenceCoeff_zero b z ha ha']
  by_cases hnk : n = Fintype.card ι
  · subst n
    simp [carlsonAssociatedRecurrencePolynomial, Fintype.card_ne_zero,
      carlsonAssociatedRecurrenceCoeff_card hsum ha ha',
      ← carlsonElementarySymmetric_card z, carlsonElementarySymmetric]
  have hp (m : ℕ) (hm : 0 < m) (w : ℂ) :
      (ascPochhammer ℂ m).eval w =
        w * (ascPochhammer ℂ (m - 1)).eval (w + 1) := by
    have h := congrArg (Polynomial.eval w) (ascPochhammer_succ_left ℂ (m - 1))
    simpa only [Nat.sub_add_cancel hm, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one] using h
  simp only [carlsonAssociatedRecurrencePolynomial, if_neg hn0, if_neg hnk,
    map_mul, MvPolynomial.eval_C, map_sub, map_sum, MvPolynomial.eval_X,
    carlsonAssociatedRecurrenceCoeff, carlsonElementarySymmetric,
    hp n (Nat.pos_of_ne_zero hn0), hp (Fintype.card ι - n) (by omega)]
  field_simp
end DirichletTransform
