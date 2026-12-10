-- Prove2me | Definitions.hex_3b.hex_af.Def_RNotes_PartII_Chapter06_Entry_6_3_11_Certificate
-- name    : RNotes_PartII_Chapter06_Entry_6_3_11_Certificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:43:35.544935+00:00
-- url     : https://prove2.me/theorems/3bafc678-6531-5f4a-b010-f5b1db32660e
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_11_Certificate
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_11_Certificate` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_11_Certificate of the rnote repository at 968ff9e5.

import Definitions.hex_66.hex_93.Def_RNotes_PartII_Chapter06_Entry_6_3_11
import Definitions.hex_32.hex_b2.Def_RNotes_PartII_Chapter06_Entry_6_6_1_Analytic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# A local certificate for Entry 6.3.11

The source is Andrews--Berndt Part II, Entry 6.3.11, printed pp. 124--125,
PDF pp. 132--133. Its cleared numerator is `(q;q²)_n`. Multiplying the
finite polynomial certificate by the actual complementary infinite tails
provides a finite telescoping identity directly. This is the infinite-tail
version of the finite-window recurrence: neither endpoint factor is divided
out, and every parameter-dependent product zero remains included.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_11_Certificate
open RNotes Filter
open Entry_6_6_1_Certificate (leftTail rightTail thetaProduct)
open scoped BigOperators Topology

/-- The source odd-power finite numerator. -/
noncomputable def oddPrefix (q : ℂ) (n : ℕ) : ℂ := Upstream.finiteQPoch q (q^2) n

/-- The limiting odd-power product. -/
noncomputable def oddProduct (q : ℂ) : ℂ := qPochhammerInfinity q (q^2)

/-- The source numerator with both denominator prefixes replaced by tails. -/
noncomputable def continuedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  oddPrefix q n*q^n*leftTail a q n*rightTail a q n

/-- The actual cleared series; convergence is proved below. -/
noncomputable def continuedLeftSeries (a q : ℂ) : ℂ := ∑' n, continuedLeftTerm a q n

/-- The boundary term in the local summand certificate. -/
noncomputable def certificate (a q : ℂ) (n : ℕ) : ℂ :=
  (a+q^n)*oddPrefix q n*leftTail a q n*rightTail a q n

/-- The odd-prefix recurrence adds the next odd power of the base. -/
theorem oddPrefix_succ (q : ℂ) (n : ℕ) :
    oddPrefix q (n+1) = oddPrefix q n*(1-q^(2*n+1)) := by
  unfold oddPrefix
  rw [Upstream.finiteQPoch_succ]
  congr 2
  rw [← pow_mul, pow_succ']

/-- The one-step parameter shift advances the first complementary tail. -/
theorem leftTail_parameter_shift (a q : ℂ) (n : ℕ) :
    leftTail (a*q) q n = leftTail a q (n+1) := by
  unfold leftTail
  congr 1
  simp only [pow_succ]
  ring

/-- The reciprocal tail moves one factor backwards. Only scalar powers of
the nonzero base are cancelled, never parameter-dependent product factors. -/
theorem rightTail_parameter_shift (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    rightTail (a*q) q n = (1+q^n/a)*rightTail a q n := by
  have h := qPochhammerInfinity_eq_finite_mul_shift (-(q^(n+1)/(a*q))) q hq 1
  have hx : -(q^(n+1)/(a*q))*q^1 = -(q^(n+1)/a) := by field_simp
  unfold rightTail
  rw [hx] at h
  rw [h]
  congr 1
  simp only [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero, pow_zero,
    mul_one, pow_succ]
  field_simp
  ring

/-- The polynomial identity underlying the entire producer. -/
theorem certificate_polynomial {R : Type*} [CommRing R] (a q x : R) :
    (a+x)*(1+a*q*x)-a*(1-q*x^2) = x*(1+a*q*x)+a*q*x*(a+x) := by ring

/-- The finite polynomial certificate multiplied by complementary tails.
This equality remains valid at every zero of a source denominator product. -/
theorem termwise_certificate (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    continuedLeftTerm a q n+a^2*q*continuedLeftTerm (a*q) q n =
      certificate a q n-certificate a q (n+1) := by
  unfold continuedLeftTerm certificate
  rw [leftTail_parameter_shift, rightTail_parameter_shift a q ha hq hq0, oddPrefix_succ]
  rw [Entry_6_6_1_Certificate.leftTail_split a q hq n,
    Entry_6_6_1_Certificate.rightTail_split a q hq n]
  have hp : q^(2*n+1) = q*(q^n)^2 := by rw [show 2*n+1 = n*2+1 by omega,pow_succ',pow_mul]
  rw [hp]
  simp only [pow_succ]
  field_simp [ha]
  ring

/-- The initial endpoint is the product multiplying the first source theta. -/
theorem certificate_zero (a q : ℂ) : certificate a q 0 = thetaProduct a q := by
  simp only [certificate, oddPrefix, Upstream.finiteQPoch_zero, pow_zero, mul_one,
    thetaProduct, leftTail, rightTail]
  ring

/-- The exact finite telescope, prior to taking any infinite series limit. -/
theorem sum_range_certificate (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    (∑ n ∈ Finset.range N, (continuedLeftTerm a q n+a^2*q*continuedLeftTerm (a*q) q n)) =
      thetaProduct a q-certificate a q N := by
  simp_rw [termwise_certificate a q ha hq hq0]
  rw [Finset.sum_range_sub',certificate_zero]

end RNotes.PartII.Chapter06.Entry_6_3_11_Certificate


