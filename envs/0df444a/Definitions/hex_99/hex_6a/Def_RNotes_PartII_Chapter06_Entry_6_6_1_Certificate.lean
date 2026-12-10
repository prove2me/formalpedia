-- Prove2me | Definitions.hex_99.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_6_1_Certificate
-- name    : RNotes_PartII_Chapter06_Entry_6_6_1_Certificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:32:36.992827+00:00
-- url     : https://prove2.me/theorems/996a2a2c-3e07-54bf-90a8-3ef1d270b525
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_6_1_Certificate
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_6_1_Certificate` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_6_1_Certificate of the rnote repository at 968ff9e5.

import Definitions.hex_c9.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_6_1
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# A denominator-free summand certificate for Entry 6.6.1

The source display is Andrews--Berndt Part II, Entry 6.6.1, printed p. 147,
full-volume PDF p. 155. This file supplies an elementary alternative to the
printed transformation: a finite q-product recurrence and a telescoping
identity for the complementary-tail summands. No clearing product is
cancelled; only the source parameter and the temporarily nonzero base are
inverted in the shifted-parameter normalization.
-/

namespace RNotes.PartII.Chapter06.Entry_6_6_1_Certificate
open RNotes
open scoped BigOperators

/-- The finite numerator `(q^(n+1);q)_n` in the printed left summand. -/
noncomputable def finiteNumerator (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (q^(n+1)) q n

/-- Moving the finite interval of factors one step to the right adds two
terminal factors and removes one initial factor. Factoring a difference of
squares proves this recurrence without division, even when factors vanish. -/
theorem finiteNumerator_succ (q : ℂ) (n : ℕ) :
    finiteNumerator q (n+1) = finiteNumerator q n *
      (1-q^(2*n+1))*(1+q^(n+1)) := by
  cases n with
  | zero => norm_num [finiteNumerator, Upstream.finiteQPoch_succ]; ring
  | succ n =>
    change Upstream.finiteQPoch (q^(n+3)) q (n+2) =
      Upstream.finiteQPoch (q^(n+2)) q (n+1) *
        (1-q^(2*(n+1)+1))*(1+q^((n+1)+1))
    rw [Upstream.finiteQPoch_succ (q^(n+3)) q (n+1),
      Upstream.finiteQPoch_succ (q^(n+3)) q n,
      finiteQPoch_succ_head (q^(n+2)) q n]
    have hshift : q^(n+2)*q = q^(n+3) := by rw [← pow_succ]
    have hfirst : q^(n+3)*q^n = q^(2*(n+1)+1) := by
      rw [← pow_add]
      congr 1
      omega
    have hlast : q^(n+3)*q^(n+1) = (q^(n+2))^2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    rw [hshift, hfirst, hlast]
    ring

/-- The first complementary tail, after removing `n` factors of `(-a*q;q)`. -/
noncomputable def leftTail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-(a*q^(n+1))) q

/-- The reciprocal-parameter tail, after removing `n` factors of `(-q/a;q)`. -/
noncomputable def rightTail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-(q^(n+1)/a)) q

/-- The actual product-tail replacement of the printed quotient summand.
The numerator is unchanged and the two finite denominators become tails. -/
noncomputable def continuedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  finiteNumerator q n*q^n*leftTail a q n*rightTail a q n

/-- A boundary certificate with the shifted first tail already multiplied
in. Its definition contains no quotient by a possibly vanishing product. -/
noncomputable def certificate (a q : ℂ) (n : ℕ) : ℂ :=
  (1+a*q)*(a+q^n)*finiteNumerator q n*leftTail a q (n+1)*rightTail a q n

/-- The product multiplying the first partial theta in the cleared identity. -/
noncomputable def thetaProduct (a q : ℂ) : ℂ :=
  (1+a)*qPochhammerInfinity (-a*q) q*qPochhammerInfinity (-(q/a)) q

/-- Extracting the first factor of the left complementary tail is legitimate
without a nonvanishing condition on the factor or either tail. -/
theorem leftTail_split (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    leftTail a q n = (1+a*q^(n+1))*leftTail a q (n+1) := by
  have h := qPochhammerInfinity_eq_finite_mul_shift (-(a*q^(n+1))) q hq 1
  have hp : -(a*q^(n+1))*q^1 = -(a*q^((n+1)+1)) := by
    simp only [pow_succ]
    ring
  rw [hp] at h
  simpa [leftTail, Upstream.finiteQPoch, RNotesQseries.qPoch] using h

/-- The reciprocal-parameter tail has the same first-factor splitting, with
no product regularity required. -/
theorem rightTail_split (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    rightTail a q n = (1+q^(n+1)/a)*rightTail a q (n+1) := by
  have h := qPochhammerInfinity_eq_finite_mul_shift (-(q^(n+1)/a)) q hq 1
  have hp : -(q^(n+1)/a)*q^1 = -(q^((n+1)+1)/a) := by
    simp only [pow_succ]
    ring
  rw [hp] at h
  simpa [rightTail, Upstream.finiteQPoch, RNotesQseries.qPoch] using h

/-- Multiplication of `a` by `q²` advances the first product tail twice. -/
theorem leftTail_parameter_shift (a q : ℂ) (n : ℕ) :
    leftTail (a*q^2) q n = leftTail a q (n+2) := by
  unfold leftTail
  congr 1
  rw [show n+2+1 = (n+1)+2 by omega, pow_add]
  ring

/-- The same parameter shift moves the reciprocal tail two factors earlier.
Only `a` and `q` are inverted; all product factors are retained. -/
theorem rightTail_parameter_shift (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    rightTail (a*q^2) q n =
      (1+q^n/(a*q))*(1+q^n/a)*rightTail a q n := by
  have h := qPochhammerInfinity_eq_finite_mul_shift (-(q^(n+1)/(a*q^2))) q hq 2
  have hp : -(q^(n+1)/(a*q^2))*q^2 = -(q^(n+1)/a) := by
    field_simp [ha,hq0]
  rw [hp] at h
  unfold rightTail
  rw [h]
  congr 1
  simp [Upstream.finiteQPoch, RNotesQseries.qPoch, pow_succ]
  field_simp [ha,hq0]

/-- The polynomial core of the summand certificate, valid in every
commutative ring. Multiplying this equality by the shared tail products
proves the analytic term identity without cancelling those products. -/
theorem certificate_polynomial {R : Type*} [CommRing R] (a q x : R) :
    (1+a*q)*((a+x)*(1+a*q^2*x)-a*(1-q*x^2)*(1+q*x)) =
      x*((1+a*q*x)*(1+a*q^2*x)+a*q^2*(a*q+x)*(a+x)) := by
  ring

/-- The exact summand telescope for the denominator-cleared Entry 6.6.1.
All tail splits are multiplicative; hence zeros of the source denominator
products are included. The nonzero base is used solely to normalize the
reciprocal parameter after the shift `a ↦ a*q²`. -/
theorem termwise_certificate (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    continuedLeftTerm a q n + a^3*q^3*continuedLeftTerm (a*q^2) q n =
      certificate a q n - certificate a q (n+1) := by
  unfold continuedLeftTerm certificate
  rw [leftTail_parameter_shift, rightTail_parameter_shift a q ha hq hq0,
    finiteNumerator_succ]
  rw [leftTail_split a q hq n, leftTail_split a q hq (n+1), rightTail_split a q hq n]
  have hp : q^(2*n+1) = q*(q^n)^2 := by
    rw [show 2*n+1 = n*2+1 by omega, pow_add, pow_mul, pow_one]
    ring
  rw [hp]
  simp only [pow_succ]
  field_simp [ha,hq0]
  ring

/-- The initial certificate is exactly the theta product of the cleared
identity, by extracting the first factor of `(-a*q;q)_infinity`. -/
theorem certificate_zero (a q : ℂ) (hq : ‖q‖ < 1) :
    certificate a q 0 = thetaProduct a q := by
  have h := leftTail_split a q hq 0
  unfold certificate thetaProduct
  simp only [pow_zero, finiteNumerator, Upstream.finiteQPoch_zero, mul_one]
  have ht : qPochhammerInfinity (-a*q) q = leftTail a q 0 := by simp [leftTail]
  rw [ht, h]
  simp only [rightTail]
  ring_nf

/-- Summing the exact certificate over a finite interval leaves only its
two endpoints. This is a finite theorem; passing to infinite sums requires
the separate convergence and boundary-limit arguments. -/
theorem sum_range_certificate (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (M : ℕ) :
    (∑ n ∈ Finset.range M, (continuedLeftTerm a q n +
      a^3*q^3*continuedLeftTerm (a*q^2) q n)) = thetaProduct a q - certificate a q M := by
  simp_rw [termwise_certificate a q ha hq hq0]
  rw [Finset.sum_range_sub', certificate_zero a q hq]

end RNotes.PartII.Chapter06.Entry_6_6_1_Certificate


