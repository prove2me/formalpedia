-- Prove2me | Definitions.hex_c1.hex_fd.Def_RNotes_PartII_Chapter04_Entry_4_3_3_Limit
-- name    : RNotes_PartII_Chapter04_Entry_4_3_3_Limit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:18:58.33398+00:00
-- url     : https://prove2.me/theorems/c1fdee29-100d-5152-a5a1-76324b52dd72
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_3_Limit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_3_Limit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 35 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_3_Limit of the rnote repository at ff7e780a.

import Definitions.hex_66.hex_46.Def_RNotes_PartII_Chapter04_Entry_4_3_3_Summability
import Definitions.hex_4f.hex_f3.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Limit

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.3: homogeneous limiting specialization

This file contains only the limiting layer.  The finite Entry 4.3.3 data and
the square-decay row-weight estimate live in `Entry_4_3_3_Summability`; the
source-neutral homogeneous limiting Bailey theorem is imported from the
`Entry_4_3_1_Limit` layer.

The specialization is `(aH, bH) = (-a, a)`.  The corrected left-hand side
uses the reduced quadratic beta, so the only cancellation there is the Euler
factor `(q;q)_n`.  On the right, odd rows vanish and even rows are normalized
without cancelling any `b` denominator.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_3

open RNotes
open Filter Topology

noncomputable section

/-- Corrected left series built from the reduced quadratic summand. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- Homogeneous right series; `H433` keeps the removable `b = 0` value. -/
noncomputable def rightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b q n

/-- The even part of the global `(-a*q^2;q)_∞` product. -/
noncomputable def aEvenProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q ^ 2) (q ^ 2)

/-- The odd part of the global `(-a*q^2;q)_∞` product. -/
noncomputable def aOddProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q ^ 3) (q ^ 2)

/-- Even shifted tail after the first `n` even factors. -/
noncomputable def aEvenTail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2)

/-- Odd shifted tail beginning at exponent `2*n+1`. -/
noncomputable def aOddTail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-a * q ^ (2 * n + 1)) (q ^ 2)

/-- One closed homogeneous row after specializing `(aH,bH)=(-a,a)`. -/
noncomputable def entry433HomogeneousRowTerm
    (a b q : ℂ) (k : ℕ) : ℂ :=
  entry433Alpha a b q k *
    Entry_4_3_1.H (-a) a q k *
    q ^ RNotesQseries.triangular k *
    qPochhammerInfinity (-a * q ^ (k + 1)) q

/-- Sum of the closed homogeneous Bailey rows before the even-row
identification with the printed right series. -/
noncomputable def entry433HomogeneousRowSeries
    (a b q : ℂ) : ℂ :=
  ∑' k : ℕ, entry433HomogeneousRowTerm a b q k

/-- The printed right summand with only the genuine even `a` prefix removed. -/
noncomputable def entry433RightCore
    (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
    H433 a b q n *
    Upstream.finiteQPoch q (q ^ 2) n *
    (1 + a * q ^ (4 * n + 1)) *
    a ^ (2 * n) * q ^ (4 * n ^ 2 + n) *
    (Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)⁻¹

/-- Raw quadratic beta, retained only for the bridge to the reduced beta.
The final limiting theorem never uses this presentation. -/
noncomputable def entry433RawBeta
    (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-b * q) (q ^ 2) n /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (-b * q) q n *
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)

/-- Squaring the base preserves the chapter disk. -/
theorem norm_sq_lt_one_specialization
    (q : ℂ) (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-! ## Exact left specialization -/

/-- At `(aH,bH)=(-a,a)`, the homogeneous numerator is exactly
`a^n * (q;q)_n`. -/
theorem H_neg_self (a q : ℂ) (n : ℕ) :
    Entry_4_3_1.H (-a) a q n =
      a ^ n * Upstream.finiteQPoch q q n := by
  induction n with
  | zero =>
      simp [Entry_4_3_1.H]
  | succ n ih =>
      rw [Entry_4_3_1.H_succ, ih,
        Upstream.finiteQPoch_succ, pow_succ]
      have hqpow : q * q ^ n = q ^ (n + 1) := by
        rw [pow_succ']
      rw [hqpow]
      ring

/-- The all-step base-`q` condition implies every genuine even base-`q²`
`a` prefix is nonzero. -/
theorem aEvenPrefix_ne_zero_of_allStep
    (a q : ℂ)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (n : ℕ) :
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0 := by
  have h := haAll (2 * n)
  have hsplit := finiteQPoch_even_odd (-a * q ^ 2) q n
  rw [hsplit] at h
  exact (mul_ne_zero_iff.mp h).1

/-- `BEvenAdmissible` is exactly the nonvanishing of the reduced denominator
at the original index `n`. -/
theorem entry433ReducedBDenominator_ne_zero
    (b q : ℂ) (hbEven : BEvenAdmissible b q) (n : ℕ) :
    reducedBDenominator b q n ≠ 0 := by
  unfold reducedBDenominator
  exact hbEven (n / 2)

/-- On the temporary raw-`b` locus, the raw quadratic beta equals the reduced
beta.  This is the only place where the raw base-`q` `b` denominator is
cancelled. -/
theorem entry433RawBeta_eq_entry433Beta
    (a b q : ℂ)
    (hraw : BRawAdmissible b q)
    (hbEven : BEvenAdmissible b q)
    (n : ℕ) :
    entry433RawBeta a b q n = entry433Beta a b q n := by
  have hrawN :
      Upstream.finiteQPoch (-b * q) q n ≠ 0 :=
    hraw n
  have hredN : reducedBDenominator b q n ≠ 0 :=
    entry433ReducedBDenominator_ne_zero b q hbEven n
  have hratio :
      Upstream.finiteQPoch (-b * q) (q ^ 2) n /
          Upstream.finiteQPoch (-b * q) q n =
        reducedBNumerator b q n /
          reducedBDenominator b q n := by
    apply (div_eq_div_iff hrawN hredN).2
    simpa [mul_comm] using b_ratio_cleared b q n
  calc
    entry433RawBeta a b q n =
        (Upstream.finiteQPoch (-b * q) (q ^ 2) n /
            Upstream.finiteQPoch (-b * q) q n) /
          (Upstream.finiteQPoch q q n *
            Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n) := by
      unfold entry433RawBeta
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ =
        (reducedBNumerator b q n /
            reducedBDenominator b q n) /
          (Upstream.finiteQPoch q q n *
            Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n) := by
      rw [hratio]
    _ = entry433Beta a b q n := by
      unfold entry433Beta
      simp only [div_eq_mul_inv, mul_inv]
      ring

/-- The reduced beta weight is exactly the corrected left summand.  The only
nonvanishing used here is `(q;q)_n ≠ 0`. -/
theorem homogeneousLeftTerm_eq_leftTerm
    (a b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Entry_4_3_1.H (-a) a q n *
        q ^ RNotesQseries.triangular n *
        entry433Beta a b q n =
      leftTerm a b q n := by
  have hEuler :
      Upstream.finiteQPoch q q n ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq n
  have hcancel :
      Upstream.finiteQPoch q q n *
          (Upstream.finiteQPoch q q n)⁻¹ = 1 :=
    mul_inv_cancel₀ hEuler
  rw [H_neg_self]
  unfold entry433Beta leftTerm
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ =
        (Upstream.finiteQPoch q q n *
            (Upstream.finiteQPoch q q n)⁻¹) *
          (reducedBNumerator b q n *
            a ^ n * q ^ RNotesQseries.triangular n *
            (Upstream.finiteQPoch
              (-a * q ^ 2) (q ^ 2) n)⁻¹ *
            (reducedBDenominator b q n)⁻¹) := by
      ring
    _ = _ := by
      rw [hcancel]
      ring

/-- Raw-beta version of the same specialization.  Its extra raw/even `b`
hypotheses are confined to this bridge and do not propagate to the limiting
identity. -/
theorem entry433RawBetaWeight_eq_leftTerm
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (hraw : BRawAdmissible b q)
    (hbEven : BEvenAdmissible b q)
    (n : ℕ) :
    Entry_4_3_1.H (-a) a q n *
        q ^ RNotesQseries.triangular n *
        entry433RawBeta a b q n =
      leftTerm a b q n := by
  rw [entry433RawBeta_eq_entry433Beta a b q hraw hbEven n]
  exact homogeneousLeftTerm_eq_leftTerm a b q hq n

/-- Termwise left specialization. -/
theorem homogeneousLeftSeries_eq_leftSeries
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
      Entry_4_3_1.H (-a) a q n *
        q ^ RNotesQseries.triangular n *
        entry433Beta a b q n) =
      leftSeries a b q := by
  unfold leftSeries
  exact tsum_congr (homogeneousLeftTerm_eq_leftTerm a b q hq)

/-! ## Square-decay row weight and double-series summability -/

/-- The exact double-kernel summability input.  The outer weight
`(‖a‖ + ‖a*q‖)^k` controls the full homogeneous numerator, including its
parameter-shift contribution. -/
theorem entry433DoubleTerm_summable_allStep
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (hbEven : BEvenAdmissible b q) :
    Summable
      (Function.uncurry
        (Entry_4_3_1.entry431DoubleTerm
          (-a) a q (entry433Alpha a b q))) := by
  have hq431 : Entry_4_3_1.chapterDomain q := by
    simpa [Entry_4_3_1.chapterDomain] using hq
  have haAll431 :
      ∀ n : ℕ,
        Upstream.finiteQPoch ((-a) * q ^ 2) q n ≠ 0 := by
    intro n
    simpa only [show (-a) * q ^ 2 = -a * q ^ 2 by ring]
      using haAll n
  have houter :=
    entry433Alpha_rowWeight_summable a b q hq hbEven
  apply
    Entry_4_3_1.entry431DoubleTerm_summable_of_rowWeight
      (-a) a q (entry433Alpha a b q) hq431 haAll431
  simpa only [neg_mul, norm_neg] using houter

/-! ## Exact product splits for even rows -/

/-- The base-`q` row tail splits into odd and even base-`q²` tails. -/
theorem homogeneousTail_even_odd
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInfinity (-a * q ^ (2 * n + 1)) q =
      aOddTail a q n * aEvenTail a q n := by
  have h :=
    qPochhammerInfinity_even_odd
      (-a * q ^ (2 * n + 1)) q hq
  have hparam :
      -(a * q ^ (2 * n + 1) * q) =
        -a * q ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega,
      pow_succ]
    ring
  unfold aOddTail aEvenTail
  simpa [hparam] using h

/-- The global even product is its finite prefix times the shifted tail. -/
theorem aEvenProduct_split
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    aEvenProduct a q =
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
        aEvenTail a q n := by
  have hq2 := norm_sq_lt_one_specialization q hq
  have h :=
    qPochhammerInfinity_eq_finite_mul_shift
      (-a * q ^ 2) (q ^ 2) hq2 n
  have hshift :
      -(a * q ^ 2 * (q ^ 2) ^ n) =
        -a * q ^ (2 * n + 2) := by
    rw [(pow_mul q 2 n).symm,
      show 2 * n + 2 = 2 + 2 * n by omega,
      pow_add]
    ring
  unfold aEvenProduct aEvenTail
  simpa [hshift] using h

/-- The full base-`q` product is the product of its even and odd parts. -/
theorem aFullProduct_even_odd
    (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-a * q ^ 2) q =
      aEvenProduct a q * aOddProduct a q := by
  have h := qPochhammerInfinity_even_odd (-a * q ^ 2) q hq
  have hparam : -(a * q ^ 2 * q) = -a * q ^ 3 := by
    ring
  unfold aEvenProduct aOddProduct
  simpa [hparam] using h

/-- The VWP continuation absorbs exactly the moving odd tail.  This is
cross-multiplied and remains valid at `1 + a*q = 0`. -/
theorem vwp_times_odd_tail
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
        (-a * q) (q ^ 2) n * aOddTail a q n =
      (1 + a * q ^ (4 * n + 1)) * aOddProduct a q := by
  have hq2 := norm_sq_lt_one_specialization q hq
  cases n with
  | zero =>
      have hsplit :=
        qPochhammerInfinity_eq_finite_mul_shift
          (-a * q) (q ^ 2) hq2 1
      have hfinite :
          Upstream.finiteQPoch (-a * q) (q ^ 2) 1 =
            1 + a * q := by
        rw [Entry_4_3_1.finiteQPoch_one]
        ring
      have hshift :
          (-a * q) * (q ^ 2) ^ 1 = -a * q ^ 3 := by
        norm_num
        ring
      rw [hfinite, hshift] at hsplit
      simpa [aOddTail, aOddProduct,
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
        using hsplit
  | succ n =>
      have hsplit :=
        qPochhammerInfinity_eq_finite_mul_shift
          (-a * q ^ 3) (q ^ 2) hq2 n
      have hshift :
          (-a * q ^ 3) * (q ^ 2) ^ n =
            -a * q ^ (2 * n + 3) := by
        rw [(pow_mul q 2 n).symm,
          show 2 * n + 3 = 3 + 2 * n by omega,
          pow_add]
        ring
      rw [hshift] at hsplit
      have hhigh :
          (-a * q) * (q ^ 2) ^ (2 * (n + 1)) =
            -a * q ^ (4 * (n + 1) + 1) := by
        calc
          (-a * q) * (q ^ 2) ^ (2 * (n + 1)) =
              (-a * q) * q ^ (2 * (2 * (n + 1))) := by
                rw [(pow_mul q 2 (2 * (n + 1))).symm]
          _ = -a * q ^ (4 * (n + 1) + 1) := by
            rw [show 4 * (n + 1) + 1 =
                1 + 4 * (n + 1) by omega,
              pow_add]
            simp only [pow_one]
            ring
      unfold aOddTail aOddProduct
      simp only [
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
      rw [hhigh,
        show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
        show (-a * q) * q ^ 2 = -a * q ^ 3 by ring]
      calc
        (1 - -a * q ^ (4 * (n + 1) + 1)) *
              Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n *
              qPochhammerInfinity (-a * q ^ (2 * n + 3)) (q ^ 2) =
            (1 + a * q ^ (4 * (n + 1) + 1)) *
              (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n *
                qPochhammerInfinity (-a * q ^ (2 * n + 3)) (q ^ 2)) := by
          ring
        _ = (1 + a * q ^ (4 * (n + 1) + 1)) *
              qPochhammerInfinity (-a * q ^ 3) (q ^ 2) := by
          rw [← hsplit]

/-- The quadratic alpha power and the outer triangular weight give the
printed exponent `4*n^2+n`. -/
theorem entry433_even_exponent (n : ℕ) :
    2 * n ^ 2 + RNotesQseries.triangular (2 * n) =
      4 * n ^ 2 + n := by
  have htri := RNotesQseries.two_mul_triangular (2 * n)
  nlinarith

/-! ## Exact even-row algebra -/

/-- Isolate the inverse genuine even `a` prefix from the printed right term. -/
theorem rightTerm_eq_rightCore
    (a b q : ℂ) (n : ℕ) :
    rightTerm a b q n =
      entry433RightCore a b q n *
        (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹ := by
  unfold rightTerm entry433RightCore
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem inv_product_mul_left
    (x y : ℂ) (hx : x ≠ 0) :
    (x * y)⁻¹ * x = y⁻¹ := by
  rw [mul_inv]
  have hcancel : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  calc
    x⁻¹ * y⁻¹ * x = (x * x⁻¹) * y⁻¹ := by ring
    _ = y⁻¹ := by rw [hcancel, one_mul]

/-- Odd homogeneous rows vanish identically. -/
@[simp] theorem entry433HomogeneousRowTerm_odd
    (a b q : ℂ) (n : ℕ) :
    entry433HomogeneousRowTerm a b q (2 * n + 1) = 0 := by
  simp [entry433HomogeneousRowTerm, entry433Alpha_odd]

/-- An even homogeneous row is the right core times the global odd product
and the shifted even tail.  The only denominator cancelled here is the Euler
`(q²;q²)_n` prefix; the `b` inverse is left untouched. -/
theorem entry433HomogeneousRowTerm_even_eq_core
    (a b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    entry433HomogeneousRowTerm a b q (2 * n) =
      entry433RightCore a b q n *
        aOddProduct a q * aEvenTail a q n := by
  have hq2 := norm_sq_lt_one_specialization q hq
  have hEuler2 := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hcancel :
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)⁻¹ *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) n =
        (Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)⁻¹ :=
    inv_product_mul_left
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)
      (Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)
      hEuler2
  have htail := homogeneousTail_even_odd a q hq n
  have hvwp := vwp_times_odd_tail a q hq n
  have hexp := entry433_even_exponent n
  unfold entry433HomogeneousRowTerm
  rw [entry433Alpha_even]
  unfold entry433EvenAlpha
  rw [H_neg_self, euler_even_odd, htail]
  simp only [div_eq_mul_inv]
  calc
    ((-1 : ℂ) ^ n *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) n *
          H433 a b q n * q ^ (2 * n ^ 2) *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)⁻¹) *
        (a ^ (2 * n) *
          (Upstream.finiteQPoch q (q ^ 2) n *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)) *
        q ^ RNotesQseries.triangular (2 * n) *
        (aOddTail a q n * aEvenTail a q n) =
      ((-1 : ℂ) ^ n *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) n *
          H433 a b q n * q ^ (2 * n ^ 2)) *
        ((Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)⁻¹ *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) *
        (a ^ (2 * n) * Upstream.finiteQPoch q (q ^ 2) n *
          q ^ RNotesQseries.triangular (2 * n) *
          (aOddTail a q n * aEvenTail a q n)) := by
        ring
    _ = ((-1 : ℂ) ^ n *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) n *
          H433 a b q n * q ^ (2 * n ^ 2)) *
        (Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)⁻¹ *
        (a ^ (2 * n) * Upstream.finiteQPoch q (q ^ 2) n *
          q ^ RNotesQseries.triangular (2 * n) *
          (aOddTail a q n * aEvenTail a q n)) := by
        rw [hcancel]
    _ = ((-1 : ℂ) ^ n * H433 a b q n *
          Upstream.finiteQPoch q (q ^ 2) n * a ^ (2 * n) *
          (q ^ (2 * n ^ 2) *
            q ^ RNotesQseries.triangular (2 * n)) *
          (Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)⁻¹) *
        (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
          (-a * q) (q ^ 2) n * aOddTail a q n) *
        aEvenTail a q n := by
        ring
    _ = entry433RightCore a b q n *
        aOddProduct a q * aEvenTail a q n := by
      rw [hvwp, ← pow_add, hexp]
      unfold entry433RightCore
      ring

/-- On the all-step `a` locus, an even row is exactly the printed right term
multiplied by the two global `a` products. -/
theorem entry433HomogeneousRowTerm_even
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haAll :
      ∀ m : ℕ,
        Upstream.finiteQPoch (-a * q ^ 2) q m ≠ 0)
    (n : ℕ) :
    entry433HomogeneousRowTerm a b q (2 * n) =
      aEvenProduct a q * aOddProduct a q * rightTerm a b q n := by
  have hp := aEvenPrefix_ne_zero_of_allStep a q haAll n
  have hsplit := aEvenProduct_split a q hq n
  have hcancel :
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹ = 1 :=
    mul_inv_cancel₀ hp
  have htail :
      aEvenProduct a q *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹ =
        aEvenTail a q n := by
    rw [hsplit]
    calc
      (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          aEvenTail a q n) *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹ =
        (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹) *
          aEvenTail a q n := by ring
      _ = aEvenTail a q n := by rw [hcancel, one_mul]
  rw [entry433HomogeneousRowTerm_even_eq_core a b q hq n,
    rightTerm_eq_rightCore]
  calc
    entry433RightCore a b q n * aOddProduct a q * aEvenTail a q n =
        entry433RightCore a b q n * aOddProduct a q *
          (aEvenProduct a q *
            (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹) := by
      rw [htail]
    _ = aEvenProduct a q * aOddProduct a q *
        (entry433RightCore a b q n *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹) := by
      ring

/-! ## Closed-row summability and parity elimination -/

/-- The closed-row series is summable from the square-decay row weight.
Internally the exact `H(-a,a)` row only needs `‖a‖^k`, which is dominated by
`(‖a‖ + ‖a*q‖)^k`; the public input retains the stronger reusable weight. -/
theorem entry433HomogeneousRowTerm_summable_of_rowWeight
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (houter :
      Summable
        (fun k : ℕ =>
          ‖entry433Alpha a b q k‖ *
            (‖a‖ + ‖a * q‖) ^ k *
            ‖q ^ RNotesQseries.triangular k‖)) :
    Summable (entry433HomogeneousRowTerm a b q) := by
  have houterA :
      Summable
        (fun k : ℕ =>
          ‖entry433Alpha a b q k‖ * ‖a‖ ^ k *
            ‖q ^ RNotesQseries.triangular k‖) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ houter
    intro k
    have haW : ‖a‖ ≤ ‖a‖ + ‖a * q‖ :=
      le_add_of_nonneg_right (norm_nonneg (a * q))
    have haWk :
        ‖a‖ ^ k ≤ (‖a‖ + ‖a * q‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg a) haW k
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left haWk
        (norm_nonneg (entry433Alpha a b q k)))
      (norm_nonneg (q ^ RNotesQseries.triangular k))
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q q hq
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)).trans (hCq 0)
  have ht :
      Tendsto
        (fun k : ℕ =>
          qPochhammerInfinity ((-a * q) * q ^ k) q)
        atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow (-a * q) q hq
  obtain ⟨Ct, hCt⟩ :=
    (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  have hCt0 : 0 ≤ Ct := by
    have h0 := hCt
      (qPochhammerInfinity ((-a * q) * q ^ 0) q) ⟨0, rfl⟩
    exact (norm_nonneg _).trans h0
  have hmajor :
      Summable
        (fun k : ℕ =>
          (Cq * Ct) *
            (‖entry433Alpha a b q k‖ * ‖a‖ ^ k *
              ‖q ^ RNotesQseries.triangular k‖)) :=
    houterA.mul_left (Cq * Ct)
  apply hmajor.of_norm_bounded
  intro k
  have htailArg :
      -a * q ^ (k + 1) = (-a * q) * q ^ k := by
    rw [pow_succ']
    ring
  have htail :
      ‖qPochhammerInfinity (-a * q ^ (k + 1)) q‖ ≤ Ct := by
    rw [htailArg]
    exact hCt _ ⟨k, rfl⟩
  rw [entry433HomogeneousRowTerm, H_neg_self]
  simp only [norm_mul, norm_pow]
  calc
    ‖entry433Alpha a b q k‖ *
          (‖a‖ ^ k * ‖Upstream.finiteQPoch q q k‖) *
          ‖q‖ ^ RNotesQseries.triangular k *
          ‖qPochhammerInfinity (-a * q ^ (k + 1)) q‖ ≤
        ‖entry433Alpha a b q k‖ *
          (‖a‖ ^ k * Cq) *
          ‖q‖ ^ RNotesQseries.triangular k * Ct := by
      gcongr
      · exact hCq k
    _ = (Cq * Ct) *
        (‖entry433Alpha a b q k‖ * ‖a‖ ^ k *
          ‖q‖ ^ RNotesQseries.triangular k) := by
      ring

/-- Convenience wrapper consuming the established Entry 4.3.3 row weight. -/
theorem entry433HomogeneousRowTerm_summable
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (hbEven : BEvenAdmissible b q) :
    Summable (entry433HomogeneousRowTerm a b q) := by
  exact entry433HomogeneousRowTerm_summable_of_rowWeight
    a b q hq (entry433Alpha_rowWeight_summable a b q hq hbEven)

/-- The closed-row tsum contains only the even-index contribution. -/
theorem entry433HomogeneousRowSeries_eq_evenTsum
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (hbEven : BEvenAdmissible b q) :
    entry433HomogeneousRowSeries a b q =
      ∑' n : ℕ, entry433HomogeneousRowTerm a b q (2 * n) := by
  have hs := entry433HomogeneousRowTerm_summable a b q hq hbEven
  have hse :
      Summable
        (fun n : ℕ => entry433HomogeneousRowTerm a b q (2 * n)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hso :
      Summable
        (fun n : ℕ => entry433HomogeneousRowTerm a b q (2 * n + 1)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hsplit :=
    tsum_even_add_odd
      (f := entry433HomogeneousRowTerm a b q) hse hso
  have hodd :
      (∑' n : ℕ,
        entry433HomogeneousRowTerm a b q (2 * n + 1)) = 0 := by
    calc
      (∑' n : ℕ,
          entry433HomogeneousRowTerm a b q (2 * n + 1)) =
          ∑' _n : ℕ, (0 : ℂ) := by
        apply tsum_congr
        intro n
        exact entry433HomogeneousRowTerm_odd a b q n
      _ = 0 := by simp
  unfold entry433HomogeneousRowSeries
  rw [← hsplit, hodd, add_zero]

/-- The even-row tsum is the printed homogeneous right series times the two
global `a` products. -/
theorem entry433HomogeneousRowSeries_eq_products_mul_rightSeries
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haAll :
      ∀ m : ℕ,
        Upstream.finiteQPoch (-a * q ^ 2) q m ≠ 0)
    (hbEven : BEvenAdmissible b q) :
    entry433HomogeneousRowSeries a b q =
      aEvenProduct a q * aOddProduct a q * rightSeries a b q := by
  rw [entry433HomogeneousRowSeries_eq_evenTsum a b q hq hbEven]
  unfold rightSeries
  calc
    (∑' n : ℕ, entry433HomogeneousRowTerm a b q (2 * n)) =
        ∑' n : ℕ,
          (aEvenProduct a q * aOddProduct a q) * rightTerm a b q n := by
      apply tsum_congr
      intro n
      rw [entry433HomogeneousRowTerm_even a b q hq haAll n]
    _ = (aEvenProduct a q * aOddProduct a q) *
        (∑' n : ℕ, rightTerm a b q n) := by
      rw [tsum_mul_left]

/-! ## Homogeneous limiting Bailey specialization -/

/-- The source-neutral homogeneous limiting theorem at `(aH,bH)=(-a,a)`,
specialized to the Entry 4.3.3 alpha and reduced beta. -/
theorem homogeneousLimitingBailey_entry433
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (hbEven : BEvenAdmissible b q)
    (hbailey :
      ∀ N : ℕ,
        (∑ k ∈ Finset.range (N + 1),
          entry433Alpha a b q k /
            (Upstream.finiteQPoch q q (N - k) *
              Upstream.finiteQPoch (-a * q ^ 2) q (N + k))) =
          entry433Beta a b q N) :
    qPochhammerInfinity (-a * q ^ 2) q * leftSeries a b q =
      entry433HomogeneousRowSeries a b q := by
  have hq431 : Entry_4_3_1.chapterDomain q := by
    simpa [Entry_4_3_1.chapterDomain] using hq
  have haAll431 :
      ∀ n : ℕ,
        Upstream.finiteQPoch ((-a) * q ^ 2) q n ≠ 0 := by
    intro n
    simpa only [show (-a) * q ^ 2 = -a * q ^ 2 by ring]
      using haAll n
  have hbailey431 :
      ∀ N : ℕ,
        (∑ k ∈ Finset.range (N + 1),
          entry433Alpha a b q k /
            (Upstream.finiteQPoch q q (N - k) *
              Upstream.finiteQPoch ((-a) * q ^ 2) q (N + k))) =
          entry433Beta a b q N := by
    intro N
    simpa only [show (-a) * q ^ 2 = -a * q ^ 2 by ring]
      using hbailey N
  have hdouble :=
    entry433DoubleTerm_summable_allStep
      a b q hq haAll hbEven
  have hhom :=
    Entry_4_3_1.homogeneousLimitingBailey
      (-a) a q (entry433Alpha a b q) (entry433Beta a b q)
      hq431 haAll431 hbailey431 hdouble
  rw [show (-a) * q ^ 2 = -a * q ^ 2 by ring] at hhom
  calc
    qPochhammerInfinity (-a * q ^ 2) q * leftSeries a b q =
        qPochhammerInfinity (-a * q ^ 2) q *
          (∑' n : ℕ,
            Entry_4_3_1.H (-a) a q n *
              q ^ RNotesQseries.triangular n *
              entry433Beta a b q n) := by
      rw [homogeneousLeftSeries_eq_leftSeries a b q hq]
    _ = entry433HomogeneousRowSeries a b q := by
      simpa [entry433HomogeneousRowSeries,
        entry433HomogeneousRowTerm] using hhom

/-- Entry 4.3.3 on the temporary all-step `a` locus, before any density or
continuity extension. -/
theorem entry433_identity_allStep
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0)
    (hbEven : BEvenAdmissible b q)
    (hbailey :
      ∀ N : ℕ,
        (∑ k ∈ Finset.range (N + 1),
          entry433Alpha a b q k /
            (Upstream.finiteQPoch q q (N - k) *
              Upstream.finiteQPoch (-a * q ^ 2) q (N + k))) =
          entry433Beta a b q N) :
    leftSeries a b q = rightSeries a b q := by
  have hlim :=
    homogeneousLimitingBailey_entry433
      a b q hq haAll hbEven hbailey
  have hrows :=
    entry433HomogeneousRowSeries_eq_products_mul_rightSeries
      a b q hq haAll hbEven
  have hsplit := aFullProduct_even_odd a q hq
  have hprodEq :
      (aEvenProduct a q * aOddProduct a q) * leftSeries a b q =
        (aEvenProduct a q * aOddProduct a q) * rightSeries a b q := by
    calc
      (aEvenProduct a q * aOddProduct a q) * leftSeries a b q =
          qPochhammerInfinity (-a * q ^ 2) q * leftSeries a b q := by
        rw [hsplit]
      _ = entry433HomogeneousRowSeries a b q := hlim
      _ = (aEvenProduct a q * aOddProduct a q) *
          rightSeries a b q := hrows
  have hfull : qPochhammerInfinity (-a * q ^ 2) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-a * q ^ 2) q hq haAll
  have hprod : aEvenProduct a q * aOddProduct a q ≠ 0 := by
    rw [← hsplit]
    exact hfull
  exact mul_left_cancel₀ hprod hprodEq

end

end RNotes.PartII.Chapter04.Entry_4_3_3


