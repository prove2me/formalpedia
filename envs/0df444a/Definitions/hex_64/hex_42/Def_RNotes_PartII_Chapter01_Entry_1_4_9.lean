-- Prove2me | Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
-- name    : RNotes_PartII_Chapter01_Entry_1_4_9
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:34:43.025152+00:00
-- url     : https://prove2.me/theorems/6442edd0-6f93-5fc2-bba9-9cf7be4c73d7
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_9
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_9` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_9 of the rnote repository at 163a232e.

import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.9

The source writes `phi(-q)` for `f(-q,-q)` and states

`phi(-q) * sum n, q^(n(n+1)/2) / (q;q)_n^2
  = sum n, (-1)^n q^(n(n+1)/2) / (q^2;q^2)_n`.

We prove the equivalent product-multiplied identity used in the source's
second proof.  Splitting each outside infinite product at `n` leaves a shifted
tail.  Euler expansion of that tail produces an absolutely summable double
series.  The two sides differ only by interchanging its indices.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_9

open RNotes
open scoped Topology

/-! ## Source statement -/

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Ramanujan's `phi(-q)`, represented by the direct bilateral theta series. -/
noncomputable def phiNeg (q : ℂ) : ℂ :=
  ramanujanTheta (-q) (-q)

/-- The summand multiplied by `phi(-q)` in Entry 1.4.9. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n) ^ 2

/-- The series multiplied by `phi(-q)`. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The summand on the right side of Entry 1.4.9. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The series on the right side of Entry 1.4.9. -/
noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

/-- Entry 1.4.9 in the notation printed by the book. -/
noncomputable def statement (q : ℂ) : Prop :=
  phiNeg q * leftSeries q = rightSeries q

/-- The equivalent product-multiplied form `(1.4.16)` used by the proof. -/
noncomputable def crossMultipliedStatement (q : ℂ) : Prop :=
  qPochhammerInfinity q q * leftSeries q =
    qPochhammerInfinity (-q) q * rightSeries q

/-! ## The symmetric double series -/

/-- The double-series kernel.  The sign is attached to the second index;
interchanging the indices moves it to the first index. -/
noncomputable def doubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm q 1 n *
    Entry_1_4_6.eulerParameterTerm q (-1) m * q ^ (n * m)

/-- A row of the double series is Euler's expansion of
`(q^(n+1);q)_infinity`. -/
theorem doubleTerm_eq_leftEulerTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      Entry_1_4_6.eulerParameterTerm q 1 n *
        Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  have hpower : (-(q ^ n)) ^ m = (-1 : ℂ) ^ m * q ^ (n * m) := by
    rw [show -(q ^ n) = (-1 : ℂ) * q ^ n by ring, mul_pow, ← pow_mul]
  rw [hpower]
  simp only [one_pow]
  ring

/-- After swapping the indices, a row is Euler's expansion of
`(-q^(n+1);q)_infinity`. -/
theorem doubleTerm_swap_eq_rightEulerTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q m n =
      Entry_1_4_6.eulerParameterTerm q (-1) n *
        Entry_1_4_6.eulerParameterTerm q (q ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  have hpower : q ^ (m * n) = (q ^ n) ^ m := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hpower]
  simp only [one_pow]
  ring

/-- The double series is absolutely summable.  Its two Euler factors have
quadratic decay, while the mixed power `q^(n*m)` has norm at most one. -/
theorem doubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm q)) := by
  have hOne := Entry_1_4_8.eulerParameterSeries_summable q 1 hq
  have hNeg := Entry_1_4_8.eulerParameterSeries_summable q (-1) hq
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖Entry_1_4_6.eulerParameterTerm q 1 p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) p.2‖) :=
    hOne.norm.mul_of_nonneg hNeg.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hqpow : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖Entry_1_4_6.eulerParameterTerm q 1 n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ * ‖q‖ ^ (n * m) ≤
        (‖Entry_1_4_6.eulerParameterTerm q 1 n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖) * 1 :=
      mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = ‖Entry_1_4_6.eulerParameterTerm q 1 n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ := by ring

/-- Evaluation of a row by Euler's product formula. -/
theorem leftRow_eq (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑' m : ℕ, doubleTerm q n m) =
      Entry_1_4_6.eulerParameterTerm q 1 n *
        qPochhammerInfinity (q ^ (n + 1)) q := by
  calc
    (∑' m : ℕ, doubleTerm q n m) =
        ∑' m : ℕ,
          Entry_1_4_6.eulerParameterTerm q 1 n *
            Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m :=
      tsum_congr (doubleTerm_eq_leftEulerTerm q n)
    _ = Entry_1_4_6.eulerParameterTerm q 1 n *
          Entry_1_4_6.eulerParameterSeries q (-(q ^ n)) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_4_6.eulerParameterTerm q 1 n *
          qPochhammerInfinity (-(-(q ^ n)) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q (-(q ^ n)) hq]
    _ = Entry_1_4_6.eulerParameterTerm q 1 n *
          qPochhammerInfinity (q ^ (n + 1)) q := by
      rw [show -(-(q ^ n)) * q = q ^ (n + 1) by
        rw [neg_neg, pow_succ']
        ring]

/-- Evaluation of a row after interchanging the two indices. -/
theorem rightRow_eq (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑' m : ℕ, doubleTerm q m n) =
      Entry_1_4_6.eulerParameterTerm q (-1) n *
        qPochhammerInfinity (-(q ^ (n + 1))) q := by
  calc
    (∑' m : ℕ, doubleTerm q m n) =
        ∑' m : ℕ,
          Entry_1_4_6.eulerParameterTerm q (-1) n *
            Entry_1_4_6.eulerParameterTerm q (q ^ n) m :=
      tsum_congr (doubleTerm_swap_eq_rightEulerTerm q n)
    _ = Entry_1_4_6.eulerParameterTerm q (-1) n *
          Entry_1_4_6.eulerParameterSeries q (q ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_4_6.eulerParameterTerm q (-1) n *
          qPochhammerInfinity (-(q ^ n) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q (q ^ n) hq]
    _ = Entry_1_4_6.eulerParameterTerm q (-1) n *
          qPochhammerInfinity (-(q ^ (n + 1))) q := by
      rw [show -(q ^ n) * q = -(q ^ (n + 1)) by rw [pow_succ']; ring]

/-! ## Finite-prefix bridges -/

/-- Multiplying a left summand by `(q;q)_infinity` gives a row of the
double series. -/
theorem leftProductTerm_eq_row (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    qPochhammerInfinity q q * leftTerm q n =
      ∑' m : ℕ, doubleTerm q n m := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq n
  have hfinite := finiteEulerPochhammer_ne_zero q hq n
  rw [leftRow_eq q hq n, hsplit]
  unfold leftTerm Entry_1_4_6.eulerParameterTerm
  rw [show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  field_simp [hfinite]
  ring

/-- The finite denominator on the right is the product
`(q;q)_n*(-q;q)_n`. -/
theorem rightFiniteDenominator (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n =
      RNotes.Upstream.finiteQPoch q q n *
        RNotes.Upstream.finiteQPoch (-q) q n :=
  (Entry_1_4_2.finite_euler_mul_neg q n).symm

/-- Multiplying a right summand by `(-q;q)_infinity` gives a row after
interchanging the two double-series indices. -/
theorem rightProductTerm_eq_row (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    qPochhammerInfinity (-q) q * rightTerm q n =
      ∑' m : ℕ, doubleTerm q m n := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift (-q) q hq n
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hfinite := finiteEulerPochhammer_ne_zero q hq n
  have hfinite2 := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hfiniteNeg : RNotes.Upstream.finiteQPoch (-q) q n ≠ 0 := by
    intro hz
    have hmul := Entry_1_4_2.finite_euler_mul_neg q n
    rw [hz, mul_zero] at hmul
    exact hfinite2 hmul.symm
  rw [rightRow_eq q hq n, hsplit]
  unfold rightTerm Entry_1_4_6.eulerParameterTerm
  rw [show -q * q ^ n = -(q ^ (n + 1)) by rw [pow_succ']; ring,
    rightFiniteDenominator]
  field_simp [hfinite, hfiniteNeg, hfinite2]

/-! ## Convergence and the product-multiplied identity -/

/-- The source-left series is absolutely summable. -/
theorem leftSeries_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  have hrows := (doubleTerm_summable q hq).prod
  have hscaled :
      Summable (fun n : ℕ => qPochhammerInfinity q q * leftTerm q n) :=
    hrows.congr fun n => (leftProductTerm_eq_row q hq n).symm
  exact (summable_mul_left_iff (eulerPochhammerInfinity_ne_zero q hq)).mp hscaled

/-- The source-right series is absolutely summable. -/
theorem rightSeries_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (rightTerm q) := by
  have hrows :
      Summable (fun n : ℕ => ∑' m : ℕ, doubleTerm q m n) := by
    simpa [Function.comp_def] using
      (doubleTerm_summable q hq).prod_symm.prod
  have hneg : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  have hscaled :
      Summable (fun n : ℕ => qPochhammerInfinity (-q) q * rightTerm q n) :=
    hrows.congr fun n => (rightProductTerm_eq_row q hq n).symm
  exact (summable_mul_left_iff hneg).mp hscaled

/-- The product-multiplied identity is exactly the equality of the two
orders of summation of the symmetric double series. -/
theorem crossMultiplied (q : ℂ) (hq : chapterDomain q) :
    crossMultipliedStatement q := by
  have hdouble := doubleTerm_summable q hq
  rw [crossMultipliedStatement, leftSeries, rightSeries,
    ← tsum_mul_left, ← tsum_mul_left]
  calc
    (∑' n : ℕ, qPochhammerInfinity q q * leftTerm q n) =
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm q n m :=
      tsum_congr (leftProductTerm_eq_row q hq)
    _ = ∑' n : ℕ, ∑' m : ℕ, doubleTerm q m n :=
      hdouble.tsum_comm.symm
    _ = ∑' n : ℕ, qPochhammerInfinity (-q) q * rightTerm q n :=
      tsum_congr fun n => (rightProductTerm_eq_row q hq n).symm

/-! ## Ramanujan's theta notation and the source identity -/

/-- Jacobi's triple product and elementary q-product algebra give the exact
product representation of the source's `phi(-q)`. -/
theorem phiNeg_mul_neg_product (q : ℂ) (hq : chapterDomain q) :
    phiNeg q * qPochhammerInfinity (-q) q =
      qPochhammerInfinity q q := by
  by_cases hq0 : q = 0
  · subst q
    simp [phiNeg, ramanujanTheta_right_zero, qPochhammerInfinity,
      qPochhammerFactor]
  · have hq2 : ‖(-q) * (-q)‖ < 1 := by
      simpa [show (-q) * (-q) = q ^ 2 by ring] using
        Heine.norm_sq_lt_one q hq
    have htheta :=
      ramanujanTheta_eq_thetaProduct (-q) (-q)
        (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr hq0) hq2
    have heven := qPochhammerInfinity_even_odd q q hq
    have heven' :
        qPochhammerInfinity q q =
          qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (q ^ 2) (q ^ 2) := by
      simpa [pow_two] using heven
    have hmul := qPochhammerInfinity_mul_neg q q hq
    rw [phiNeg, htheta]
    simp only [ramanujanThetaProduct, neg_neg]
    rw [show (-q) * (-q) = q ^ 2 by ring]
    calc
      (qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (q ^ 2) (q ^ 2)) *
          qPochhammerInfinity (-q) q =
        qPochhammerInfinity q (q ^ 2) *
          ((qPochhammerInfinity q (q ^ 2) *
              qPochhammerInfinity (q ^ 2) (q ^ 2)) *
            qPochhammerInfinity (-q) q) := by ring
      _ = qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
        rw [← heven', hmul]
        exact heven'.symm
      _ = qPochhammerInfinity q q := heven'.symm

/-- This is equation `(1.4.9)` in the source: the bilateral theta value is
the quotient `(q;q)_infinity/(-q;q)_infinity`. -/
theorem phiNeg_eq_product_quotient (q : ℂ) (hq : chapterDomain q) :
    phiNeg q =
      qPochhammerInfinity q q / qPochhammerInfinity (-q) q := by
  have hneg : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  exact (eq_div_iff hneg).2 (phiNeg_mul_neg_product q hq)

/-- The adopted direct theta notation and the finite denominator
factorization agree exactly with equations `(1.4.9)` and `(1.4.15)` in the
book. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) :
    phiNeg q =
        qPochhammerInfinity q q / qPochhammerInfinity (-q) q ∧
      ∀ n : ℕ,
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n =
          RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch (-q) q n :=
  ⟨phiNeg_eq_product_quotient q hq, rightFiniteDenominator q⟩

/-- Entry 1.4.9 on the chapter domain. -/
theorem identity (q : ℂ) (hq : chapterDomain q) :
    statement q := by
  have hcross := crossMultiplied q hq
  have hphi := phiNeg_mul_neg_product q hq
  have hneg : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  rw [crossMultipliedStatement] at hcross
  rw [statement]
  apply mul_left_cancel₀ hneg
  calc
    qPochhammerInfinity (-q) q * (phiNeg q * leftSeries q) =
        (phiNeg q * qPochhammerInfinity (-q) q) * leftSeries q := by ring
    _ = qPochhammerInfinity q q * leftSeries q := by rw [hphi]
    _ = qPochhammerInfinity (-q) q * rightSeries q := hcross

end RNotes.PartII.Chapter01.Entry_1_4_9


