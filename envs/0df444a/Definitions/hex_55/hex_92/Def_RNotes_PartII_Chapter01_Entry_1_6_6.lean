-- Prove2me | Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
-- name    : RNotes_PartII_Chapter01_Entry_1_6_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:12:35.530184+00:00
-- url     : https://prove2.me/theorems/55927e7a-a4d8-52da-97b7-e01a59cc4ea3
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_6_6
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_6_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 19 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_6_6 of the rnote repository at 163a232e.

import Definitions.hex_40.hex_74.Def_RNotes_PartII_Chapter01_Entry_1_6_5
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.6.6

Entry 1.6.6, printed page 27 and notebook page 35, recalls

    psi(q) = sum n>=0, q^(n(n+1)/2)

and states

    sum n>=0, (-1)^n q^(n^2+n) /
      ((q^2;q^2)_n (1-q^(2n+1))) = psi(q).

The source specializes Entry 1.6.5 at `a=-1`, evaluates the remaining
Euler series, and simplifies the products by Gauss's formula for `psi`.
We formalize that route without treating the Gauss formula as a black box.
The triangular series is reindexed as Ramanujan's bilateral theta series
`f(q^3,q)`.  Jacobi's product then reduces to the desired product by three
elementary even--odd/sign-pair factorizations.
-/

namespace RNotes.PartII.Chapter01.Entry_1_6_6

open RNotes
open scoped Topology

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The source-left summand.  The exponent is kept in the printed form
`n^2+n`; it is twice the forward triangular number. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n ^ 2 + n) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      (1 - q ^ (2 * n + 1)))

noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- Ramanujan's `psi` summand. -/
noncomputable def psiTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ RNotesQseries.triangular n

/-- Ramanujan's `psi(q)` in its defining unilateral-series form. -/
noncomputable def psi (q : ℂ) : ℂ :=
  ∑' n : ℕ, psiTerm q n

/-- Entry 1.6.6 exactly as printed, with `psi` expanded by its definition. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q = psi q

/-- The chapter disk excludes every denominator printed in Entry 1.6.6. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    (∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0) ∧
    (∀ n : ℕ, 1 - q ^ (2 * n + 1) ≠ 0) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have h165 := Entry_1_6_5.safeDomain_denominatorAdmissible
    (-1) q (by constructor <;> first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq )
  constructor
  · exact finiteEulerPochhammer_ne_zero (q ^ 2) hq2
  · intro n
    first | exact h165.1 n | (have hsimpa_aux := h165.1 n; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h165.1 n; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using h165.1 n

/-! ## The elementary Gauss product for `psi` -/

/-- The exponent of the nonnegative theta term is the even-indexed
triangular number. -/
theorem evenThetaExponent (n : ℕ) :
    3 * n + 4 * Nat.choose n 2 =
      RNotesQseries.triangular (2 * n) := by
  induction n with
  | zero => simp [RNotesQseries.triangular]
  | succ n ih =>
      rw [RNotes.choose_two_succ]
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        RNotesQseries.triangular_succ,
        RNotesQseries.triangular_succ]
      omega

/-- The exponent of the negative theta term is the odd-indexed triangular
number. -/
theorem oddThetaExponent (n : ℕ) :
    (n + 1) + 4 * Nat.choose (n + 1) 2 =
      RNotesQseries.triangular (2 * n + 1) := by
  rw [RNotes.choose_two_succ]
  have heven := evenThetaExponent n
  rw [show 2 * n + 1 = 2 * n + 1 by rfl,
    RNotesQseries.triangular_succ]
  omega

/-- The standard equivalence `Int ~= Nat` enumerates the theta terms of
`f(q^3,q)` in exactly the order of the triangular exponents. -/
theorem thetaTerm_eq_psiTerm (q : ℂ) (z : ℤ) :
    ramanujanThetaTerm (q ^ 3) q z =
      psiTerm q (Equiv.intEquivNat z) := by
  cases z with
  | ofNat n =>
      change ramanujanThetaTerm (q ^ 3) q (n : ℤ) =
        psiTerm q (2 * n)
      rw [ramanujanThetaTerm_natCast]
      unfold thetaNatTerm psiTerm
      rw [show q ^ 3 * q = q ^ 4 by ring,
        ← pow_mul q 3 n, ← pow_mul q 4 (Nat.choose n 2),
        ← pow_add, evenThetaExponent]
  | negSucc n =>
      change ramanujanThetaTerm (q ^ 3) q (Int.negSucc n) =
        psiTerm q (2 * n + 1)
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
        ramanujanThetaTerm_neg_natCast]
      unfold thetaNatTerm psiTerm
      rw [show q ^ 3 * q = q ^ 4 by ring,
        ← pow_mul q 4 (Nat.choose (n + 1) 2),
        ← pow_add, oddThetaExponent]

/-- The defining unilateral series for `psi` is the bilateral theta
`f(q^3,q)`.  This is a pure reindexing, not an analytic continuation. -/
theorem psi_eq_theta (q : ℂ) :
    psi q = ramanujanTheta (q ^ 3) q := by
  rw [psi, ramanujanTheta]
  calc
    (∑' n : ℕ, psiTerm q n) =
        ∑' z : ℤ, psiTerm q (Equiv.intEquivNat z) :=
      (Equiv.intEquivNat.tsum_eq (psiTerm q)).symm
    _ = ∑' z : ℤ, ramanujanThetaTerm (q ^ 3) q z := by
      exact tsum_congr fun z => (thetaTerm_eq_psiTerm q z).symm

/-- Three elementary product splittings turn the direct Jacobi product for
`f(q^3,q)` into `(q^2;q^2)_infinity (-q;q)_infinity`. -/
theorem thetaProduct_eq_gaussProduct (q : ℂ) (hq : chapterDomain q) :
    ramanujanThetaProduct (q ^ 3) q =
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
        qPochhammerInfinity (-q) q := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hneg :
      qPochhammerInfinity (-q) q =
        qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    simpa [show (-q) * q = -q ^ 2 by ring] using
      qPochhammerInfinity_even_odd (-q) q hq
  have hodd :
      qPochhammerInfinity (-q) (q ^ 2) =
        qPochhammerInfinity (-q) (q ^ 4) *
          qPochhammerInfinity (-q ^ 3) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show (-q) * q ^ 2 = -q ^ 3 by ring] using
      qPochhammerInfinity_even_odd (-q) (q ^ 2) hq2
  have hsign :
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    have h := qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 2) hq2
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
    exact h
  rw [ramanujanThetaProduct, hneg, hodd]
  calc
    qPochhammerInfinity (-q ^ 3) (q ^ 4) *
          qPochhammerInfinity (-q) (q ^ 4) *
            qPochhammerInfinity (q ^ 4) (q ^ 4) =
        qPochhammerInfinity (q ^ 4) (q ^ 4) *
          (qPochhammerInfinity (-q) (q ^ 4) *
            qPochhammerInfinity (-q ^ 3) (q ^ 4)) := by ring
    _ = (qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2)) *
          (qPochhammerInfinity (-q) (q ^ 4) *
            qPochhammerInfinity (-q ^ 3) (q ^ 4)) := by rw [hsign]
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (qPochhammerInfinity (-q) (q ^ 4) *
            qPochhammerInfinity (-q ^ 3) (q ^ 4) *
              qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by ring

/-- Gauss's triangular-number product, derived from a termwise reindexing
and elementary factor pairing. -/
theorem psi_eq_gaussProduct (q : ℂ) (hq : chapterDomain q) :
    psi q = qPochhammerInfinity (q ^ 2) (q ^ 2) *
      qPochhammerInfinity (-q) q := by
  by_cases hq0 : q = 0
  · subst q
    rw [psi]
    have hpsi : (∑' n : ℕ, psiTerm 0 n) = 1 := by
      rw [tsum_eq_single 0]
      · simp [psiTerm, RNotesQseries.triangular]
      · intro n hn
        have hn0 : 0 < n := Nat.pos_of_ne_zero hn
        have hle : n ≤ RNotesQseries.triangular n := by
          rw [← Entry_1_6_1.backwardTriangular_add]
          omega
        have hnpos : 0 < RNotesQseries.triangular n := by
          omega
        simp [psiTerm, Nat.ne_of_gt hnpos]
    rw [hpsi]
    simp [qPochhammerInfinity, qPochhammerFactor]
  · have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
    have hq4 : ‖q ^ 3 * q‖ < 1 := by
      simpa [show q ^ 3 * q = q ^ 4 by ring] using
        Entry_1_4_14.norm_q_four_lt_one q hq
    calc
      psi q = ramanujanTheta (q ^ 3) q := psi_eq_theta q
      _ = ramanujanThetaProduct (q ^ 3) q :=
        ramanujanTheta_eq_thetaProduct (q ^ 3) q hq3 hq0 hq4
      _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q) q :=
        thetaProduct_eq_gaussProduct q hq

/-! ## Specialization of Entry 1.6.5 -/

theorem entry165SafeDomain (q : ℂ) (hq : chapterDomain q) :
    Entry_1_6_5.safeDomain (-1) q := by
  constructor
  · exact hq
  · first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq

/-- The printed left summand is literally the `a=-1` summand of Entry
1.6.5 after rewriting twice the triangular number. -/
theorem leftTerm_eq_entry165 (q : ℂ) (n : ℕ) :
    leftTerm q n = Entry_1_6_5.leftTerm (-1) q n := by
  unfold leftTerm Entry_1_6_5.leftTerm
  rw [RNotesQseries.two_mul_triangular]
  ring

theorem leftSeries_eq_entry165 (q : ℂ) :
    leftSeries q = Entry_1_6_5.leftSeries (-1) q := by
  rw [leftSeries, Entry_1_6_5.leftSeries]
  exact tsum_congr (leftTerm_eq_entry165 q)

/-- At `a=-1`, the right series in Entry 1.6.5 is Euler's parameter series
with parameter one. -/
theorem entry165RightSeries_eq_eulerSeries (q : ℂ) :
    Entry_1_6_5.rightSeries (-1) q =
      Entry_1_4_6.eulerParameterSeries q 1 := by
  rw [Entry_1_6_5.rightSeries, Entry_1_4_6.eulerParameterSeries]
  apply tsum_congr
  intro n
  unfold Entry_1_6_5.rightTerm Entry_1_4_6.eulerParameterTerm
  ring_nf

/-- Entry 1.6.6 follows from the safe `a=-1` specialization of Entry 1.6.5,
Euler's series-product identity, and the elementary Gauss product above. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  have h165 := Entry_1_6_5.correctedIdentity (-1) q
    (entry165SafeDomain q hq)
  rw [Entry_1_6_5.correctedStatement, Entry_1_6_5.literalStatement] at h165
  rw [statement, leftSeries_eq_entry165, h165,
    entry165RightSeries_eq_eulerSeries,
    Entry_1_4_6.eulerParameterSeries_eq_product q 1 hq]
  simpa using psi_eq_gaussProduct q hq |>.symm

/-- This theorem records the exact specialization and product simplification
used in the source proof. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) :
    leftSeries q = psi q :=
  identity q hq

end RNotes.PartII.Chapter01.Entry_1_6_6


