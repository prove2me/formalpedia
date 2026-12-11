-- Prove2me | Definitions.hex_e5.hex_d0.Def_RNotes_PartIII_Chapter09_Basic
-- name    : RNotes_PartIII_Chapter09_Basic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:11:59.299549+00:00
-- url     : https://prove2.me/theorems/e5d069c3-be26-5504-b69e-a8540766502f
-- title:
--   Lost Notebook formalization support module PartIII.Chapter09.Basic
-- statement:
--   Support module `RNotes.PartIII.Chapter09.Basic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter09.Basic of the rnote repository at 0b235231.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part III, Chapter 9: circular-summation basics

This file supplies the shared notation for Chapter 9 and the lattice-series
realization of `F_n` from equation (9.2.12).

The analytic values are kept total, in the same style as the existing
`ramanujanTheta` and `qPochhammerInfinity` interfaces.  Separate predicates
record the convergence hypotheses used by source theorems.
-/

namespace RNotes.PartIII.Chapter09

open RNotes
open scoped BigOperators

noncomputable section

/-! ## Source domains -/

/-- The source convergence condition for Ramanujan's two-parameter theta
function `f(a,b)`. -/
def thetaDomain (a b : ℂ) : Prop :=
  ‖a * b‖ < 1

/-- The ordinary open unit disk used by the one-variable q-series. -/
def qDisk (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Entry 9.1.1 assumes a positive integer `n` and `|ab| < 1`. -/
def circularDomain (n : ℕ) (a b : ℂ) : Prop :=
  0 < n ∧ thetaDomain a b

/-- Natural domain for the lattice realization of `F_n(q)`. -/
def fnDomain (n : ℕ) (q : ℂ) : Prop :=
  0 < n ∧ qDisk q

/-! ## Chapter-9 notation -/

/-- Ramanujan's general theta function `f(a,b)`. -/
noncomputable abbrev thetaF (a b : ℂ) : ℂ :=
  RNotes.ramanujanTheta a b

/-- Ramanujan's `phi(q) = sum_{k in Z} q^(k^2)`. -/
noncomputable def phi (q : ℂ) : ℂ :=
  ∑' k : ℤ, q ^ (k ^ 2)

/-- The summand in Ramanujan's
`psi(q) = sum_{k >= 0} q^(k(k+1)/2)`. -/
def psiTerm (q : ℂ) (k : ℕ) : ℂ :=
  q ^ (k * (k + 1) / 2)

/-- Ramanujan's `psi(q) = sum_{k >= 0} q^(k(k+1)/2)`. -/
noncomputable def psi (q : ℂ) : ℂ :=
  ∑' k : ℕ, psiTerm q k

/-- Euler's one-variable notation `f(-q) = (q;q)_∞`. -/
noncomputable abbrev fMinus (q : ℂ) : ℂ :=
  RNotes.eulerFunction q

/-! ## Analytic meaning of the basic notation -/

/-- The printed hypothesis `|ab| < 1` makes Ramanujan's bilateral theta
series absolutely summable. -/
theorem thetaF_summable (a b : ℂ) (hab : thetaDomain a b) :
    RNotes.ThetaSummable a b := by
  exact RNotes.thetaSummable_of_norm_mul_lt_one a b
    (by simpa [thetaDomain] using hab)

/-- The Chapter-9 source domain contains precisely the theta-summability
hypothesis needed for `thetaF`. -/
theorem thetaF_summable_of_circularDomain
    {n : ℕ} {a b : ℂ} (h : circularDomain n a b) :
    RNotes.ThetaSummable a b :=
  thetaF_summable a b h.2

/-- On the unit disk, `fMinus(q)` is backed by the convergent Euler product. -/
theorem fMinus_converges (q : ℂ) (hq : qDisk q) :
    RNotes.QPochhammerConverges q q := by
  exact RNotes.qPochhammer_converges q q
    (by simpa [qDisk] using hq)

/-- The Chapter-9 `psi` summand is the existing quadratic unilateral theta
summand with both parameters equal to `q`. -/
theorem psiTerm_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    psiTerm q k = RNotes.thetaNatTerm q q k := by
  unfold psiTerm RNotes.thetaNatTerm
  rw [RNotes.forward_triangular_eq_choose_add, pow_add]
  exact mul_comm _ _

/-- `psi(q)` is summable on `|q| < 1`. -/
theorem psi_summable (q : ℂ) (hq : qDisk q) :
    Summable (psiTerm q) := by
  have hq' : ‖q‖ < 1 := by
    simpa [qDisk] using hq
  refine (RNotes.summable_thetaNatTerm q q hq').congr ?_
  intro k
  exact (psiTerm_eq_thetaNatTerm q k).symm

/-! ## The lattice series `F_n` from (9.2.12) -/

/-- The affine lattice condition in (9.2.12):
`m_1 + ... + m_n = r`, with `0 <= r < n`. -/
def latticeConstraint
    (n : ℕ) (r : Fin n) (m : Fin n → ℤ) : Prop :=
  (∑ i : Fin n, m i) = (r.val : ℤ)

/-- Integer lattice points occurring in the `r`-th slice of (9.2.12). -/
def LatticePoint (n : ℕ) (r : Fin n) : Type :=
  {m : Fin n → ℤ // latticeConstraint n r m}

/-- The integer exponent

`n * sum_i m_i^2 - r^2`

before using its non-negativity to convert it to a natural exponent. -/
def latticeExponentInt
    (n : ℕ) (r : Fin n) (m : Fin n → ℤ) : ℤ :=
  (n : ℤ) * (∑ i : Fin n, (m i) ^ 2) - (r.val : ℤ) ^ 2

/-- Cauchy--Schwarz proves that the exponent in (9.2.12) is non-negative
on the constrained lattice.

Indeed `(sum m_i)^2 <= n * sum m_i^2`; on the `r`-th slice the left side
is `r^2`. -/
theorem latticeExponentInt_nonneg
    (n : ℕ) (r : Fin n) (m : Fin n → ℤ)
    (hm : latticeConstraint n r m) :
    0 ≤ latticeExponentInt n r m := by
  have hcs :
      (∑ i : Fin n, m i) ^ 2 ≤
        (n : ℤ) * (∑ i : Fin n, (m i) ^ 2) := by
    simpa using
      (Finset.sum_mul_sq_le_sq_mul_sq
        (R := ℤ) (Finset.univ : Finset (Fin n))
        (fun _ : Fin n => (1 : ℤ)) m)
  have hsum :
      (∑ i : Fin n, m i) = (r.val : ℤ) := by
    simpa [latticeConstraint] using hm
  unfold latticeExponentInt
  exact sub_nonneg.mpr (by simpa [hsum] using hcs)

/-- The exponent in the actual q-series, now as a natural number. -/
def latticeExponent
    (n : ℕ) (r : Fin n) (m : Fin n → ℤ) : ℕ :=
  Int.toNat (latticeExponentInt n r m)

/-- On the constrained lattice, conversion to `Nat` loses no information. -/
theorem latticeExponent_cast
    (n : ℕ) (r : Fin n) (m : Fin n → ℤ)
    (hm : latticeConstraint n r m) :
    (latticeExponent n r m : ℤ) = latticeExponentInt n r m := by
  unfold latticeExponent
  exact Int.toNat_of_nonneg (latticeExponentInt_nonneg n r m hm)

/-- One term of the inner lattice sum in (9.2.12). -/
def latticeTerm
    (n : ℕ) (r : Fin n) (q : ℂ) (m : LatticePoint n r) : ℂ :=
  q ^ latticeExponent n r m.1

/-- Explicit summability evidence for each affine-lattice slice.

As with the repository's raw `ramanujanTheta` and q-Pochhammer values,
`Fn` below is total; analytic theorems should carry this predicate (or a
stronger theorem proving it from `|q| < 1`). -/
def FnSummable (n : ℕ) (q : ℂ) : Prop :=
  ∀ r : Fin n, Summable (latticeTerm n r q)

/-- Equation (9.2.12):

`F_n(q) = sum_{r=0}^{n-1} sum_{m_1+...+m_n=r}
            q^(n * sum_i m_i^2 - r^2)`.

The outer sum is finite (`r : Fin n`); the inner sum is a `tsum` over the
affine lattice slice. -/
noncomputable def Fn (n : ℕ) (q : ℂ) : ℂ :=
  ∑ r : Fin n, ∑' m : LatticePoint n r, latticeTerm n r q m

end

end RNotes.PartIII.Chapter09


