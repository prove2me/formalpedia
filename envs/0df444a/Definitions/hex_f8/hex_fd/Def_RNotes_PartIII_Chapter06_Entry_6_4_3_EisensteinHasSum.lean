-- Prove2me | Definitions.hex_f8.hex_fd.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EisensteinHasSum
-- name    : RNotes_PartIII_Chapter06_Entry_6_4_3_EisensteinHasSum
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:05:25.180707+00:00
-- url     : https://prove2.me/theorems/f8fdc6da-20ab-5bfb-b0e1-6d89c2b4a43f
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_4_3_EisensteinHasSum
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_4_3_EisensteinHasSum` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_4_3_EisensteinHasSum of the rnote repository at 10f18208.

import Definitions.hex_5d.hex_56.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_Lemmas
import Definitions.hex_e4.hex_9a.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_BernoulliNonzero
import Definitions.hex_91.hex_6b.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_PSCoe
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
UNCOMPILED SOURCE CANDIDATE, NOT RUN.
Mathlib: 8f9d9cff6bd728b17a24e163c9402775d9e6a365 (v4.28.0).
The BernoulliNonzero import is the intended integration name for the separately
supplied BernoulliNonzero.UNCOMPILED.lean; it is not claimed present at the old pin.
The divisor-fiber algebra adapts the public proof in Mathlib's
TsumDivisorsAntidiagonal.lean (Chris Birkbeck, Copyright 2025, Apache 2.0).
No private declaration is called. Public summable_prod_mul_pow is transported
across a public equivalence, then grouped by public Summable.sigma.
-/

namespace RNotes.PartIII.Chapter06.Entry_6_4_3_Period

open RNotes.PartIII.Chapter06.Entry_6_4_3_Lemmas
open scoped BigOperators

/-- Public-API sigma summability, without a private auxiliary lemma. -/
theorem summable_sigma_pnat643 (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ+ =>
      (ArithmeticFunction.sigma k (n : ℕ) : ℂ) * q ^ (n : ℕ)) := by
  classical
  have hd : Summable (fun c : (n : ℕ+) × {x // x ∈ (n : ℕ).divisorsAntidiagonal} =>
      (c.2.1.2 : ℂ) ^ k * q ^ (c.2.1.1 * c.2.1.2)) := by
    simpa only [sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors,
      Equiv.coe_fn_mk, Function.comp_def, PNat.mk_coe] using
      (sigmaAntidiagonalEquivProd.summable_iff.mpr (summable_prod_mul_pow k hq))
  refine hd.sigma.congr fun n => ?_
  simp only [tsum_fintype, Finset.univ_eq_attach]
  rw [Finset.sum_attach ((n : ℕ).divisorsAntidiagonal)
    (fun x : ℕ × ℕ => (x.2 : ℂ) ^ k * q ^ (x.1 * x.2))]
  calc
    ∑ x ∈ (n : ℕ).divisorsAntidiagonal,
        (x.2 : ℂ) ^ k * q ^ (x.1 * x.2) =
        (∑ x ∈ (n : ℕ).divisorsAntidiagonal, (x.2 : ℂ) ^ k) * q ^ (n : ℕ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [((n : ℕ).mem_divisorsAntidiagonal.mp hx).1]
    _ = (ArithmeticFunction.sigma k (n : ℕ) : ℂ) * q ^ (n : ℕ) := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ b => (b : ℂ) ^ k),
        ArithmeticFunction.sigma_apply]
      push_cast
      rfl

/-- Adding the harmless zero index preserves sigma summability. -/
theorem summable_sigma_nat643 (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (ArithmeticFunction.sigma k n : ℂ) * q ^ n) := by
  exact summable_pnat_iff_summable_nat.mp (summable_sigma_pnat643 k hq)

/-- Explicit natural-index HasSum with the positive-index sum as its value. -/
theorem hasSum_sigma_nat643 (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (ArithmeticFunction.sigma k n : ℂ) * q ^ n)
      (∑' n : ℕ+, (ArithmeticFunction.sigma k (n : ℕ) : ℂ) * q ^ (n : ℕ)) := by
  have hn := summable_sigma_nat643 k hq
  have hz : ArithmeticFunction.sigma k 0 = 0 :=
    ArithmeticFunction.sigma_eq_zero.mpr rfl
  have heq : (∑' n : ℕ, (ArithmeticFunction.sigma k n : ℂ) * q ^ n) =
      ∑' n : ℕ+, (ArithmeticFunction.sigma k (n : ℕ) : ℂ) * q ^ (n : ℕ) := by
    simpa only [hz, Nat.cast_zero, zero_mul, zero_add] using
      (tsum_zero_pnat_eq_tsum_nat hn).symm
  rw [← heq]
  exact hn.hasSum

/-- The cleared normalized Eisenstein numerator has the required actual HasSum.
The even Bernoulli denominator is proved nonzero before being cancelled. -/
theorem hasSum_eisensteinClearedPS643 {m : ℕ} (hm : 3 ≤ m) (hmeven : Even m)
    (τ : UpperHalfPlane) :
    HasSum (fun n : ℕ => (PowerSeries.coeff n (eisensteinClearedPS643 m) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ n)
      ((bernoulli m : ℂ) * ModularForm.E hm τ) := by
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) with hqdef
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hB := bernoulli_ne_zero_of_even_ge_three643 hm hmeven
  set S : ℂ := ∑' n : ℕ+, (ArithmeticFunction.sigma (m - 1) (n : ℕ) : ℂ) * q ^ (n : ℕ)
    with hSdef
  have hg : HasSum (fun n : ℕ =>
      (-(2 * (m : ℂ))) * ((ArithmeticFunction.sigma (m - 1) n : ℂ) * q ^ n))
      ((-(2 * (m : ℂ))) * S) := (hasSum_sigma_nat643 (m - 1) hq).mul_left _
  have hi : HasSum (fun n : ℕ => if n = 0 then (bernoulli m : ℂ) else 0)
      (bernoulli m : ℂ) := hasSum_ite_eq 0 _
  have hsum := hi.add hg
  have hfun : (fun n : ℕ => (PowerSeries.coeff n (eisensteinClearedPS643 m) : ℂ) * q ^ n) =
      fun n : ℕ => (if n = 0 then (bernoulli m : ℂ) else 0) +
        (-(2 * (m : ℂ))) * ((ArithmeticFunction.sigma (m - 1) n : ℂ) * q ^ n) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_ratPSCoe643]
      simp
    · rw [coeff_ratPSCoe643, eisensteinClearedPS643_coeff_pos m n hn,
        if_neg (Nat.pos_iff_ne_zero.mp hn)]
      push_cast
      ring
  rw [hfun]
  convert hsum using 1
  rw [EisensteinSeries.q_expansion_bernoulli hm hmeven τ]
  have hS : (∑' n : ℕ+, (ArithmeticFunction.sigma (m - 1) (n : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = S := by
    simp only [zpow_natCast, hSdef, hqdef]
  rw [hS]
  field_simp
  ring

end RNotes.PartIII.Chapter06.Entry_6_4_3_Period


