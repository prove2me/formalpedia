-- Prove2me | solution 1 for DirichletTransform.carlsonAssociatedRecurrenceCoeff_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:01.033486+00:00
-- url     : https://prove2.me/submissions/b1a20f6f-77f1-4e22-963c-78fcd5781d61

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Theorems.hex_84.hex_11.Thm_DirichletTransform_carlsonElementarySymmetric_card
section
open Complex
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private lemma X_mul_pderiv_esymm_card (i : ι) :
    MvPolynomial.X i * MvPolynomial.pderiv i
      (MvPolynomial.esymm ι ℂ (Fintype.card ι)) =
        MvPolynomial.esymm ι ℂ (Fintype.card ι) := by
  have he : MvPolynomial.esymm ι ℂ (Fintype.card ι) =
      MvPolynomial.monomial (∑ j : ι, Finsupp.single j 1) (1 : ℂ) := by
    simp [MvPolynomial.esymm, ← Finset.card_univ, Finset.powersetCard_self,
      MvPolynomial.monomial_sum_one, MvPolynomial.X]
  rw [he, MvPolynomial.X_mul_pderiv_monomial]
  simp
end DirichletTransform
end
end
end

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
    {a a' : ℂ} {b z : ι → ℂ}
    (hsum : a + a' = ∑ i, b i) (ha : a ≠ 0)
    (ha' : a' ≠ Fintype.card ι) :
    carlsonAssociatedRecurrenceCoeff (Fintype.card ι) a a' b z =
      -(ascPochhammer ℂ (Fintype.card ι - 1)).eval (a + 1) * ∏ i, z i := by
  have hcard : Fintype.card ι = (Fintype.card ι - 1) + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  have hp : (ascPochhammer ℂ (Fintype.card ι)).eval a =
      a * (ascPochhammer ℂ (Fintype.card ι - 1)).eval (a + 1) := by
    conv_lhs => rw [hcard, ascPochhammer_succ_left]
    simp
  have hd (i : ι) : z i * (MvPolynomial.pderiv i
      (MvPolynomial.esymm ι ℂ (Fintype.card ι))).eval z = ∏ j, z j := by
    have h := congrArg (MvPolynomial.eval z) (X_mul_pderiv_esymm_card (ι := ι) i)
    simp only [map_mul, MvPolynomial.eval_X] at h
    exact h.trans (carlsonElementarySymmetric_card z)
  have hs : (∑ i, b i * z i * (MvPolynomial.pderiv i
      (MvPolynomial.esymm ι ℂ (Fintype.card ι))).eval z) =
      (a + a') * ∏ j, z j := by
    simp_rw [mul_assoc, hd]
    rw [← Finset.sum_mul, hsum]
  simp only [carlsonAssociatedRecurrenceCoeff, Nat.sub_self, ascPochhammer_zero,
    Polynomial.eval_one, mul_one, hp, carlsonElementarySymmetric_card, hs]
  field_simp
  ring
end DirichletTransform
