-- Prove2me | Definitions.hex_2c.hex_1b.Def_RNotes_PartII_Chapter01_Entry_1_4_14
-- name    : RNotes_PartII_Chapter01_Entry_1_4_14
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:46:27.916338+00:00
-- url     : https://prove2.me/theorems/2c1b817e-3114-5e5e-8a43-ef42c4de7d99
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_14
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_14` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 66 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_14 of the rnote repository at 163a232e.

import Definitions.hex_2d.hex_a1.Def_RNotes_PartII_Chapter01_Entry_1_4_13
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.14

Andrews--Berndt, Part II, Entry 1.4.14, printed page 20 (one-based chapter
PDF page 16), records Padmavathamma's parity identity

    (q²;q⁴)∞ ∑ n≥0 (a*q²;q²)_n q^(n(n+1)/2)/(q;q)_n
      = (a*q⁴;q⁴)∞ ∑ n≥0 (a*q²;q⁴)_n q^(4n²)/(q²;q²)_(2n)
        + (a*q²;q⁴)∞ ∑ n≥0 (a*q⁴;q⁴)_n
              q^(4n²+4n+1)/(q²;q²)_(2n+1).

The chapter convention is `‖q‖ < 1`, and the entry allows every complex
`a`.  The source first substitutes `q → q²` and `b = -1/q` in Entry
1.4.13, then invokes its auxiliary equation (1.4.21), obtained from the Heine
transformation.  We preserve that architecture.  Equation (1.4.21) is proved
directly from one absolutely summable double series; the local parity identity
is the exact specialization of the already formalized Entry 1.4.13.  These
give the formula for `‖a‖ < 1`, and normal convergence plus the complex identity
theorem extends it to arbitrary `a`.  Thus the formal proof validates the
source's two displayed reductions while replacing the terse Heine limit by an
elementary q-binomial/Euler double-series argument.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_14

open RNotes
open Filter
open scoped Topology

/-! ## Source statement and the auxiliary equation (1.4.21) -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The local disk on which the source's use of Entry 1.4.13 is immediate. -/
def localDomain (a q : ℂ) : Prop :=
  chapterDomain q ∧ ‖a‖ < 1

/-- The `n`th summand on the left of Entry 1.4.14.  Its triangular q-power
dominates the polynomial growth of `(a*q²;q²)_n`, so the resulting series is
entire in `a`. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n *
      q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch q q n

/-- The source-left series before its outside factor `(q²;q⁴)∞`. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The even branch on the right of Entry 1.4.14. -/
noncomputable def firstRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 4) n *
      q ^ (4 * n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n)

/-- The even right-hand series. -/
noncomputable def firstRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstRightTerm a q n

/-- The odd branch on the right of Entry 1.4.14. -/
noncomputable def secondRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q ^ 4) (q ^ 4) n *
      q ^ (4 * n ^ 2 + 4 * n + 1) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1)

/-- The odd right-hand series. -/
noncomputable def secondRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, secondRightTerm a q n

/-- Entry 1.4.14 exactly as printed, under the chapter-wide base condition. -/
noncomputable def statement (a q : ℂ) : Prop :=
  qPochhammerInfinity (q ^ 2) (q ^ 4) * leftSeries a q =
    qPochhammerInfinity (a * q ^ 4) (q ^ 4) * firstRightSeries a q +
      qPochhammerInfinity (a * q ^ 2) (q ^ 4) * secondRightSeries a q

/-- The auxiliary series occurring in the source's equation (1.4.21).  It is
the left series of Entry 1.4.13 after `q → q²` and `b = -1/q`. -/
noncomputable def auxiliaryTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (2 * n) /
    (RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n *
      RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n)

/-- The series in equation (1.4.21). -/
noncomputable def auxiliarySeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, auxiliaryTerm a q n

/-- Equation (1.4.21), in the product-multiplied form printed by the source. -/
noncomputable def auxiliaryStatement (a q : ℂ) : Prop :=
  qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
      qPochhammerInfinity (-q) (q ^ 2) *
      qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
      auxiliarySeries a q =
    qPochhammerInfinity (q ^ 2) (q ^ 4) * leftSeries a q

/-! ## Elementary finite- and infinite-product algebra -/

/-- Squaring the chapter base preserves the open-unit-disk condition. -/
theorem norm_q_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hq

/-- The fourth power of the chapter base remains inside the unit disk. -/
theorem norm_q_four_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 4‖ < 1 := by
  rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]
  exact Heine.norm_sq_lt_one (q ^ 2) (norm_q_sq_lt_one q hq)

/-- The two `a`-products occurring in the source are the even and odd factors
of `(a*q²;q²)∞`. -/
theorem product_a_even_odd (a q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) =
      qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
        qPochhammerInfinity (a * q ^ 4) (q ^ 4) := by
  have h := qPochhammerInfinity_even_odd (a * q ^ 2) (q ^ 2)
    (norm_q_sq_lt_one q hq)
  convert h using 1; ring_nf

/-- The sign-pair and parity splittings give
`(q²;q⁴)∞*(-q;q)∞ = (-q;q²)∞`.  This is the product identity that
converts the direct double-series proof into the source's normalization of
equation (1.4.21). -/
theorem product_minus_split (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (q ^ 2) (q ^ 4) *
        qPochhammerInfinity (-q) q =
      qPochhammerInfinity (-q) (q ^ 2) := by
  have hq2 := norm_q_sq_lt_one q hq
  have hq4 := norm_q_four_lt_one q hq
  have hevenNeg :
      qPochhammerInfinity (-q) q =
        qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    convert qPochhammerInfinity_even_odd (-q) q hq using 1; ring_nf
  have hevenQ :
      qPochhammerInfinity (q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    convert qPochhammerInfinity_even_odd (q ^ 2) (q ^ 2) hq2 using 1; ring_nf
  have hmul :
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    convert qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 2) hq2 using 1; ring_nf
  have hfour : qPochhammerInfinity (q ^ 4) (q ^ 4) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 4) (q ^ 4) hq4 hq4
  have hreciprocal :
      qPochhammerInfinity (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) = 1 := by
    apply mul_right_cancel₀ hfour
    calc
      (qPochhammerInfinity (q ^ 2) (q ^ 4) *
            qPochhammerInfinity (-q ^ 2) (q ^ 2)) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) =
        (qPochhammerInfinity (q ^ 2) (q ^ 4) *
            qPochhammerInfinity (q ^ 4) (q ^ 4)) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by ring
      _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
        rw [← hevenQ]
      _ = qPochhammerInfinity (q ^ 4) (q ^ 4) := hmul
      _ = 1 * qPochhammerInfinity (q ^ 4) (q ^ 4) := by ring
  calc
    qPochhammerInfinity (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q) q =
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
          (qPochhammerInfinity (-q) (q ^ 2) *
            qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by
      rw [hevenNeg]
    _ = qPochhammerInfinity (-q) (q ^ 2) *
          (qPochhammerInfinity (q ^ 2) (q ^ 4) *
            qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by ring
    _ = qPochhammerInfinity (-q) (q ^ 2) := by
      rw [hreciprocal, mul_one]

/-- The finite denominators used in (1.4.21) satisfy the analogous parity and
sign-pair rearrangement. -/
theorem finite_auxiliary_denominator (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n *
        RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n =
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (-q) q (2 * n) := by
  have hevenNeg :
      RNotes.Upstream.finiteQPoch (-q) q (2 * n) =
        RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n := by
    convert Entry_1_4_6.finitePoch_even_odd (-q) q n using 1; ring_nf
  have hmul :
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n =
        RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n := by
    convert Entry_1_4_6.finitePoch_mul_neg (q ^ 2) (q ^ 2) n using 1; ring_nf
  calc
    RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n *
          RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n =
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n) *
          RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n := by
      rw [hmul]
    _ = RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          (RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n) := by ring
    _ = RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q) q (2 * n) := by
      rw [← hevenNeg]

/-! ## A direct proof of the source's equation (1.4.21) -/

/-- The auxiliary q-binomial argument lies in the open unit disk on the
local `a`-disk used by the source derivation. -/
theorem norm_aq_sq_lt_one (a q : ℂ) (hlocal : localDomain a q) :
    ‖a * q ^ 2‖ < 1 := by
  rw [norm_mul]
  calc
    ‖a‖ * ‖q ^ 2‖ ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left (norm_q_sq_lt_one q hlocal.1).le
        (norm_nonneg a)
    _ = ‖a‖ := by ring
    _ < 1 := hlocal.2

/-- The common kernel for equation (1.4.21).  Rows expand the shifted tail
of `(-q;q)∞`; columns are q-binomial series with base `q²`. -/
noncomputable def auxiliaryDoubleTerm (a q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
    Entry_1_4_6.eulerParameterTerm q 1 m * (q ^ 2) ^ (n * m)

/-- A row is Euler's series with parameter `(q²)^n`. -/
theorem auxiliaryDoubleTerm_eq_rowTerm (a q : ℂ) (n m : ℕ) :
    auxiliaryDoubleTerm a q n m =
      qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
        Entry_1_4_6.eulerParameterTerm q ((q ^ 2) ^ n) m := by
  unfold auxiliaryDoubleTerm Entry_1_4_6.eulerParameterTerm
  simp only [one_pow, one_mul]
  rw [← pow_mul]
  ring

/-- A column is a q-binomial series with argument
`(a*q²)*(q²)^m`. -/
theorem auxiliaryDoubleTerm_eq_columnTerm (a q : ℂ) (n m : ℕ) :
    auxiliaryDoubleTerm a q n m =
      Entry_1_4_6.eulerParameterTerm q 1 m *
        qBinomialTerm 0 (q ^ 2)
          ((a * q ^ 2) * (q ^ 2) ^ m) n := by
  unfold auxiliaryDoubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- The common double series is absolutely summable on the local source
disk.  The product of the q-binomial and Euler majorants absorbs the coupling
factor because `‖q²‖^(n*m) ≤ 1`. -/
theorem auxiliaryDoubleTerm_summable (a q : ℂ)
    (hlocal : localDomain a q) :
    Summable (Function.uncurry (auxiliaryDoubleTerm a q)) := by
  have hq2 := norm_q_sq_lt_one q hlocal.1
  have hBinomial :=
    qBinomialSeries_summable 0 (q ^ 2) (a * q ^ 2)
      hq2 (norm_aq_sq_lt_one a q hlocal)
  have hEuler :=
    Entry_1_4_8.eulerParameterSeries_summable q 1 hlocal.1
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖qBinomialTerm 0 (q ^ 2) (a * q ^ 2) p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q 1 p.2‖) :=
    hBinomial.norm.mul_of_nonneg hEuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  rw [Function.uncurry_apply_pair, auxiliaryDoubleTerm,
    norm_mul, norm_mul, norm_pow]
  calc
    ‖qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q 1 m‖ *
          ‖q ^ 2‖ ^ (n * m) ≤
        (‖qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q 1 m‖) * 1 :=
      mul_le_mul_of_nonneg_left hcross (by positivity)
    _ = ‖qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q 1 m‖ := by ring

/-! ### Row evaluation -/

/-- Euler's product formula evaluates a row as the tail
`(-q^(2n+1);q)∞`. -/
theorem auxiliaryRow_eq (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    (∑' m : ℕ, auxiliaryDoubleTerm a q n m) =
      qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
        qPochhammerInfinity (-q ^ (2 * n + 1)) q := by
  calc
    (∑' m : ℕ, auxiliaryDoubleTerm a q n m) =
        ∑' m : ℕ,
          qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
            Entry_1_4_6.eulerParameterTerm q ((q ^ 2) ^ n) m :=
      tsum_congr (auxiliaryDoubleTerm_eq_rowTerm a q n)
    _ = qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
          Entry_1_4_6.eulerParameterSeries q ((q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
          qPochhammerInfinity (-((q ^ 2) ^ n) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q ((q ^ 2) ^ n) hq]
    _ = qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
          qPochhammerInfinity (-q ^ (2 * n + 1)) q := by
      congr 2
      rw [← pow_mul, pow_add]
      ring

/-- Multiplying one auxiliary summand by `(-q;q)∞` gives one row of the
common double series.  Finite-prefix factorization and
`finite_auxiliary_denominator` are exactly the product simplification hidden
in the source's word "simplify." -/
theorem auxiliaryProductTerm_eq_row (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    qPochhammerInfinity (-q) q * auxiliaryTerm a q n =
      ∑' m : ℕ, auxiliaryDoubleTerm a q n m := by
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-q) q hq (2 * n)
  have hshift : (-q) * q ^ (2 * n) = -q ^ (2 * n + 1) := by
    rw [pow_add]
    ring
  rw [hshift] at hsplit
  have hq2 := norm_q_sq_lt_one q hq
  have hq4 := norm_q_four_lt_one q hq
  have hdenQ2 := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hdenNeg :=
    Entry_1_4_6.denominatorAdmissible_of_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq (2 * n)
  have hdenQ4 := finiteEulerPochhammer_ne_zero (q ^ 4) hq4 n
  have hdenNeg2 :=
    Entry_1_4_6.denominatorAdmissible_of_norm_lt_one
      (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2 n
  rw [auxiliaryRow_eq a q n hq, hsplit]
  unfold auxiliaryTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter,
    finite_auxiliary_denominator q n]
  field_simp [hdenQ2, hdenNeg, hdenQ4, hdenNeg2]
  rw [mul_pow, ← pow_mul]
  ring

/-! ### Column evaluation -/

/-- Every column argument remains in the q-binomial disk. -/
theorem norm_auxiliaryColumn_lt_one (a q : ℂ)
    (hlocal : localDomain a q) (m : ℕ) :
    ‖(a * q ^ 2) * (q ^ 2) ^ m‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hpow : ‖q ^ 2‖ ^ m ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) (norm_q_sq_lt_one q hlocal.1).le
  calc
    ‖a * q ^ 2‖ * ‖q ^ 2‖ ^ m ≤ ‖a * q ^ 2‖ * 1 :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg (a * q ^ 2))
    _ = ‖a * q ^ 2‖ := by ring
    _ < 1 := norm_aq_sq_lt_one a q hlocal

/-- A column is the q-binomial series with the shifted argument. -/
theorem auxiliaryColumn_eq (a q : ℂ) (m : ℕ) :
    (∑' n : ℕ, auxiliaryDoubleTerm a q n m) =
      Entry_1_4_6.eulerParameterTerm q 1 m *
        qBinomialSeries 0 (q ^ 2)
          ((a * q ^ 2) * (q ^ 2) ^ m) := by
  calc
    (∑' n : ℕ, auxiliaryDoubleTerm a q n m) =
        ∑' n : ℕ,
          Entry_1_4_6.eulerParameterTerm q 1 m *
            qBinomialTerm 0 (q ^ 2)
              ((a * q ^ 2) * (q ^ 2) ^ m) n :=
      tsum_congr fun n => auxiliaryDoubleTerm_eq_columnTerm a q n m
    _ = Entry_1_4_6.eulerParameterTerm q 1 m *
          qBinomialSeries 0 (q ^ 2)
            ((a * q ^ 2) * (q ^ 2) ^ m) := by
      rw [qBinomialSeries, tsum_mul_left]

/-- Multiplying a column by `(a*q²;q²)∞` cancels the q-binomial tail
and leaves the `m`th source-left summand. -/
theorem aProduct_mul_auxiliaryColumn (a q : ℂ) (m : ℕ)
    (hlocal : localDomain a q) :
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
        (∑' n : ℕ, auxiliaryDoubleTerm a q n m) =
      leftTerm a q m := by
  have hq2 := norm_q_sq_lt_one q hlocal.1
  have hz : ‖(a * q ^ 2) * (q ^ 2) ^ m‖ < 1 :=
    norm_auxiliaryColumn_lt_one a q hlocal m
  have hbinomial := qBinomialTheorem_crossMultiplied 0 (q ^ 2)
    ((a * q ^ 2) * (q ^ 2) ^ m) hq2 hz
  have hzero :
      qPochhammerInfinity (0 * ((a * q ^ 2) * (q ^ 2) ^ m)) (q ^ 2) = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzero] at hbinomial
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (a * q ^ 2) (q ^ 2) hq2 m
  rw [auxiliaryColumn_eq, hsplit]
  unfold Entry_1_4_6.eulerParameterTerm leftTerm
  simp only [one_pow, one_mul]
  calc
    RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
          qPochhammerInfinity ((a * q ^ 2) * (q ^ 2) ^ m) (q ^ 2) *
          (q ^ RNotesQseries.triangular m /
            RNotes.Upstream.finiteQPoch q q m *
            qBinomialSeries 0 (q ^ 2)
              ((a * q ^ 2) * (q ^ 2) ^ m)) =
        RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
          (q ^ RNotesQseries.triangular m /
            RNotes.Upstream.finiteQPoch q q m) *
          (qPochhammerInfinity
              ((a * q ^ 2) * (q ^ 2) ^ m) (q ^ 2) *
            qBinomialSeries 0 (q ^ 2)
              ((a * q ^ 2) * (q ^ 2) ^ m)) := by ring
    _ = RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
          (q ^ RNotesQseries.triangular m /
            RNotes.Upstream.finiteQPoch q q m) := by
      rw [hbinomial, mul_one]
    _ = RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
          q ^ RNotesQseries.triangular m /
            RNotes.Upstream.finiteQPoch q q m := by ring

/-! ### Assembly of equation (1.4.21) -/

/-- Before the two elementary product normalizations, equation (1.4.21) is
the equality obtained by summing the common double series in opposite orders. -/
theorem auxiliaryIdentity_raw (a q : ℂ) (hlocal : localDomain a q) :
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
        qPochhammerInfinity (-q) q * auxiliarySeries a q =
      leftSeries a q := by
  have hdouble := auxiliaryDoubleTerm_summable a q hlocal
  rw [auxiliarySeries, leftSeries]
  calc
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q) q *
          (∑' n : ℕ, auxiliaryTerm a q n) =
        qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          (∑' n : ℕ,
            qPochhammerInfinity (-q) q * auxiliaryTerm a q n) := by
      rw [tsum_mul_left]
      ring
    _ = qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          (∑' n : ℕ, ∑' m : ℕ, auxiliaryDoubleTerm a q n m) := by
      rw [tsum_congr fun n => auxiliaryProductTerm_eq_row a q n hlocal.1]
    _ = qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          (∑' m : ℕ, ∑' n : ℕ, auxiliaryDoubleTerm a q n m) := by
      rw [hdouble.tsum_comm]
    _ = ∑' m : ℕ,
          qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
            (∑' n : ℕ, auxiliaryDoubleTerm a q n m) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℕ, leftTerm a q m :=
      tsum_congr fun m => aProduct_mul_auxiliaryColumn a q m hlocal

/-- Equation (1.4.21) exactly in the source's product normalization.  The
proof is the raw double-series identity followed by the even/odd product
split for `(a*q²;q²)∞` and the sign-pair identity for `(-q;q)∞`. -/
theorem auxiliaryIdentity (a q : ℂ) (hlocal : localDomain a q) :
    auxiliaryStatement a q := by
  have hraw := auxiliaryIdentity_raw a q hlocal
  have haSplit := product_a_even_odd a q hlocal.1
  have hnegSplit := product_minus_split q hlocal.1
  rw [auxiliaryStatement]
  calc
    qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          auxiliarySeries a q =
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
          ((qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
              qPochhammerInfinity (a * q ^ 4) (q ^ 4)) *
            qPochhammerInfinity (-q) q * auxiliarySeries a q) := by
      rw [← hnegSplit]
      ring
    _ = qPochhammerInfinity (q ^ 2) (q ^ 4) *
          (qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
            qPochhammerInfinity (-q) q * auxiliarySeries a q) := by
      rw [← haSplit]
    _ = qPochhammerInfinity (q ^ 2) (q ^ 4) * leftSeries a q := by
      rw [hraw]

/-! ## The specialized parity identity from Entry 1.4.13 -/

/-- The substitution `b=-1/q`, `q→q²` is regular when `q≠0`: its
finite denominator `(b*q²;q²)_n` is exactly `(-q;q²)_n`, whose factors
cannot vanish inside the unit disk. -/
theorem specializedDenominatorAdmissible (q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Entry_1_4_13.DenominatorAdmissible (-q⁻¹) (q ^ 2) := by
  have hq2 := norm_q_sq_lt_one q hq
  have hden := Entry_1_4_6.denominatorAdmissible_of_norm_lt_one
    (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2
  intro n
  convert hden n using 1 <;> (try rfl)
  congr 2
  field_simp

/-- The literal left summand of specialized Entry 1.4.13 is the summand in
the source's equation (1.4.21). -/
theorem specializedLeftTerm_eq_auxiliaryTerm (a q : ℂ) (n : ℕ)
    (hq0 : q ≠ 0) :
    Entry_1_4_13.leftTerm a (-q⁻¹) (q ^ 2) n =
      auxiliaryTerm a q n := by
  unfold Entry_1_4_13.leftTerm auxiliaryTerm
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring,
    show (-q⁻¹) * q ^ 2 = -q by field_simp,
    mul_pow, ← pow_mul]

/-- Hence the two specialized left series agree term by term. -/
theorem specializedLeftSeries_eq_auxiliarySeries (a q : ℂ)
    (hq0 : q ≠ 0) :
    Entry_1_4_13.leftSeries a (-q⁻¹) (q ^ 2) =
      auxiliarySeries a q := by
  rw [Entry_1_4_13.leftSeries, auxiliarySeries]
  exact tsum_congr fun n => specializedLeftTerm_eq_auxiliaryTerm a q n hq0

/-- The inverse powers in the even branch of the substitution cancel the
extra `q^(2n)` and leave the exponent `4n²`. -/
theorem specializedEvenMonomial (q : ℂ) (n : ℕ) (hq0 : q ≠ 0) :
    (-q⁻¹) ^ (2 * n) * (q ^ 2) ^ (2 * n ^ 2 + n) =
      q ^ (4 * n ^ 2) := by
  rw [(by simp : Even (2 * n)).neg_pow, inv_pow, ← pow_mul]
  field_simp [pow_ne_zero _ hq0]
  rw [← pow_add]
  congr 1
  ring

/-- In the odd branch the same cancellation leaves one minus sign, which
cancels the subtraction in Entry 1.4.13. -/
theorem specializedOddMonomial (q : ℂ) (n : ℕ) (hq0 : q ≠ 0) :
    (-q⁻¹) ^ (2 * n + 1) * (q ^ 2) ^ (2 * n ^ 2 + 3 * n + 1) =
      -(q ^ (4 * n ^ 2 + 4 * n + 1)) := by
  rw [(by simp : Odd (2 * n + 1)).neg_pow, inv_pow, ← pow_mul]
  field_simp [pow_ne_zero _ hq0]
  rw [← pow_add]
  congr 1
  ring

/-- The even branch of specialized Entry 1.4.13 is the first source branch
of Entry 1.4.14. -/
theorem specializedFirstRightTerm_eq (a q : ℂ) (n : ℕ)
    (hq0 : q ≠ 0) :
    Entry_1_4_13.firstRightTerm a (-q⁻¹) (q ^ 2) n =
      firstRightTerm a q n := by
  unfold Entry_1_4_13.firstRightTerm firstRightTerm
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, mul_assoc,
    specializedEvenMonomial q n hq0]

/-- The odd branch of specialized Entry 1.4.13 is minus the second source
branch of Entry 1.4.14. -/
theorem specializedSecondRightTerm_eq (a q : ℂ) (n : ℕ)
    (hq0 : q ≠ 0) :
    Entry_1_4_13.secondRightTerm a (-q⁻¹) (q ^ 2) n =
      -secondRightTerm a q n := by
  unfold Entry_1_4_13.secondRightTerm secondRightTerm
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, mul_assoc,
    specializedOddMonomial q n hq0]
  ring

/-- The specialized even series agrees with the first right series. -/
theorem specializedFirstRightSeries_eq (a q : ℂ) (hq0 : q ≠ 0) :
    Entry_1_4_13.firstRightSeries a (-q⁻¹) (q ^ 2) =
      firstRightSeries a q := by
  rw [Entry_1_4_13.firstRightSeries, firstRightSeries]
  exact tsum_congr fun n => specializedFirstRightTerm_eq a q n hq0

/-- The specialized odd series is the negative of the second right series. -/
theorem specializedSecondRightSeries_eq (a q : ℂ) (hq0 : q ≠ 0) :
    Entry_1_4_13.secondRightSeries a (-q⁻¹) (q ^ 2) =
      -secondRightSeries a q := by
  rw [Entry_1_4_13.secondRightSeries, secondRightSeries, ← tsum_neg]
  exact tsum_congr fun n => specializedSecondRightTerm_eq a q n hq0

/-- Entry 1.4.13 after `q→q²`, `b=-1/q`, written without quotients.  This
is the first displayed identity in the printed proof of Entry 1.4.14. -/
theorem specializedParityIdentity (a q : ℂ) (hlocal : localDomain a q)
    (hq0 : q ≠ 0) :
    qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
        qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
        qPochhammerInfinity (-q) (q ^ 2) * auxiliarySeries a q =
      qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          firstRightSeries a q +
        qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          secondRightSeries a q := by
  have hsource13 : Entry_1_4_13.sourceDomain a (q ^ 2) :=
    ⟨norm_q_sq_lt_one q hlocal.1, hlocal.2⟩
  have hden := specializedDenominatorAdmissible q hlocal.1 hq0
  have hbridge := Entry_1_4_13.relationToSource
    a (-q⁻¹) (q ^ 2) hsource13 hden
  have hcorrected := Entry_1_4_13.crossMultiplied
    a (-q⁻¹) (q ^ 2) hsource13
  rw [Entry_1_4_13.crossMultipliedStatement] at hcorrected
  rw [show (-q⁻¹) * q ^ 2 = -q by field_simp,
    specializedLeftSeries_eq_auxiliarySeries a q hq0] at hbridge
  rw [← hbridge] at hcorrected
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring,
    show a * (q ^ 2) = a * q ^ 2 by ring,
    specializedFirstRightSeries_eq a q hq0,
    specializedSecondRightSeries_eq a q hq0] at hcorrected
  simpa only [mul_neg, sub_neg_eq_add, mul_assoc] using hcorrected

/-! ## Local source identity -/

/-- On `‖a‖<1` and away from the removable endpoint `q=0`, combining the
specialized parity identity with equation (1.4.21) proves Entry 1.4.14. -/
theorem localIdentity_of_q_ne_zero (a q : ℂ)
    (hlocal : localDomain a q) (hq0 : q ≠ 0) :
    statement a q := by
  have haux := auxiliaryIdentity a q hlocal
  have hparity := specializedParityIdentity a q hlocal hq0
  rw [auxiliaryStatement] at haux
  rw [statement]
  have hparity' :
      qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          auxiliarySeries a q =
        qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
            firstRightSeries a q +
          qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
            secondRightSeries a q := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hparity
  exact haux.symm.trans hparity'

/-! ## The zero-base endpoint -/

/-- Every positive-index left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    leftTerm a 0 (n + 1) = 0 := by
  have hpos : RNotesQseries.triangular (n + 1) ≠ 0 := by
    rw [RNotesQseries.triangular_succ]
    omega
  simp [leftTerm, hpos]

/-- Every positive-index even-branch summand vanishes at `q=0`. -/
theorem firstRightTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    firstRightTerm a 0 (n + 1) = 0 := by
  have hpos : 4 * (n + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (by omega))
  simp [firstRightTerm, hpos]

/-- Every odd-branch summand vanishes at `q=0`. -/
theorem secondRightTerm_q_zero (a : ℂ) (n : ℕ) :
    secondRightTerm a 0 n = 0 := by
  simp [secondRightTerm]

/-- The left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a : ℂ) :
    leftSeries a 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a n

/-- The even right series has value one at zero base. -/
@[simp] theorem firstRightSeries_q_zero (a : ℂ) :
    firstRightSeries a 0 = 1 := by
  rw [firstRightSeries, tsum_eq_single 0]
  · simp [firstRightTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact firstRightTerm_q_zero_succ a n

/-- The odd right series vanishes at zero base. -/
@[simp] theorem secondRightSeries_q_zero (a : ℂ) :
    secondRightSeries a 0 = 0 := by
  rw [secondRightSeries]
  simp_rw [secondRightTerm_q_zero]
  exact tsum_zero

/-- The printed identity holds at the removable base endpoint `q=0`. -/
theorem identity_q_zero (a : ℂ) : statement a 0 := by
  simp [statement, qPochhammerInfinity, qPochhammerFactor]

/-! ## Entire dependence on the parameter -/

/-- The fixed coefficient multiplying `(a*q²;q²)_n` in the left series. -/
noncomputable def leftWeight (q : ℂ) (n : ℕ) : ℂ :=
  q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch q q n

/-- The fixed coefficient multiplying `(a*q²;q⁴)_n` in the even branch. -/
noncomputable def firstRightWeight (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (4 * n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n)

/-- The fixed coefficient multiplying `(a*q⁴;q⁴)_n` in the odd branch. -/
noncomputable def secondRightWeight (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (4 * n ^ 2 + 4 * n + 1) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1)

/-- A triangular norm majorant remains summable after multiplication by any
nonnegative exponential factor. -/
theorem summable_pow_mul_of_norm_le_triangular
    (weight : ℕ → ℂ) (Q : ℂ) (C K : ℝ)
    (hQ : ‖Q‖ < 1) (hK : 0 ≤ K)
    (hweight : ∀ n, ‖weight n‖ ≤
      C * ‖Q ^ RNotesQseries.triangular n‖) :
    Summable (fun n : ℕ => K ^ n * ‖weight n‖) := by
  have hs :=
    (EntirePochSeries.summable_pow_mul_triangular K Q hK hQ).mul_left C
  refine hs.of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  calc
    K ^ n * ‖weight n‖ ≤
        K ^ n * (C * ‖Q ^ RNotesQseries.triangular n‖) := by
      gcongr
      exact hweight n
    _ = C * (K ^ n * ‖Q ^ RNotesQseries.triangular n‖) := by ring

/-- The same triangular majorant absorbs the linear factor produced by
termwise differentiation. -/
theorem summable_natCast_mul_pow_of_norm_le_triangular
    (weight : ℕ → ℂ) (Q : ℂ) (C K : ℝ)
    (hQ : ‖Q‖ < 1) (hK : 0 ≤ K)
    (hweight : ∀ n, ‖weight n‖ ≤
      C * ‖Q ^ RNotesQseries.triangular n‖) :
    Summable (fun n : ℕ => (n : ℝ) * K ^ n * ‖weight n‖) := by
  have hs :=
    (EntirePochSeries.summable_natCast_mul_pow_mul_triangular
      K Q hK hQ).mul_left C
  refine hs.of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  calc
    (n : ℝ) * K ^ n * ‖weight n‖ ≤
        (n : ℝ) * K ^ n *
          (C * ‖Q ^ RNotesQseries.triangular n‖) := by
      gcongr
      exact hweight n
    _ = C * ((n : ℝ) * K ^ n *
          ‖Q ^ RNotesQseries.triangular n‖) := by ring

/-- The `q^(4n²)` tail is bounded by a triangular tail with base `q²`. -/
theorem norm_fourSqPower_le_sqBaseTriangular (q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    ‖q ^ (4 * n ^ 2)‖ ≤
      ‖(q ^ 2) ^ RNotesQseries.triangular n‖ := by
  have heq :
      (q ^ 2) ^ RNotesQseries.triangular n =
        q ^ (2 * RNotesQseries.triangular n) := by
    rw [← pow_mul]
  rw [heq, norm_pow, norm_pow]
  apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
  have ht := RNotesQseries.two_mul_triangular n
  nlinarith

/-- The shifted odd tail is also bounded by the same triangular tail. -/
theorem norm_fourSqFourPower_le_sqBaseTriangular (q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    ‖q ^ (4 * n ^ 2 + 4 * n + 1)‖ ≤
      ‖(q ^ 2) ^ RNotesQseries.triangular n‖ := by
  have heq :
      (q ^ 2) ^ RNotesQseries.triangular n =
        q ^ (2 * RNotesQseries.triangular n) := by
    rw [← pow_mul]
  rw [heq, norm_pow, norm_pow]
  apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
  have ht := RNotesQseries.two_mul_triangular n
  nlinarith

/-- The left source series is entire in `a`. -/
theorem differentiable_leftSeries (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (fun a : ℂ => leftSeries a q) := by
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
      (eulerPochhammerInfinity_ne_zero q hq)
  have hweight : ∀ n, ‖leftWeight q n‖ ≤
      C * ‖q ^ RNotesQseries.triangular n‖ := by
    intro n
    rw [leftWeight, div_eq_mul_inv, norm_mul]
    calc
      ‖q ^ RNotesQseries.triangular n‖ *
          ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤
        ‖q ^ RNotesQseries.triangular n‖ * C := by
          gcongr
          exact hC n
      _ = C * ‖q ^ RNotesQseries.triangular n‖ := by ring
  have hd := EntirePochSeries.differentiable_linearPochSeries
    (q ^ 2) (q ^ 2) (leftWeight q) (norm_q_sq_lt_one q hq)
    (fun K hK => summable_pow_mul_of_norm_le_triangular
      (leftWeight q) q C K hq hK hweight)
    (fun K hK => summable_natCast_mul_pow_of_norm_le_triangular
      (leftWeight q) q C K hq hK hweight)
  have hseries :
      (fun a : ℂ => leftSeries a q) =
        EntirePochSeries.linearPochSeries
          (q ^ 2) (q ^ 2) (leftWeight q) := by
    funext a
    apply tsum_congr
    intro n
    unfold leftTerm leftWeight EntirePochSeries.linearPochSeriesTerm
    ring
  rw [hseries]
  exact hd

/-- The even right source series is entire in `a`. -/
theorem differentiable_firstRightSeries (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (fun a : ℂ => firstRightSeries a q) := by
  have hq2 := norm_q_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  have hweight : ∀ n, ‖firstRightWeight q n‖ ≤
      C * ‖(q ^ 2) ^ RNotesQseries.triangular n‖ := by
    intro n
    rw [firstRightWeight, div_eq_mul_inv, norm_mul]
    calc
      ‖q ^ (4 * n ^ 2)‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n))⁻¹‖ ≤
        ‖(q ^ 2) ^ RNotesQseries.triangular n‖ * C := by
          gcongr
          · exact norm_fourSqPower_le_sqBaseTriangular q hq n
          · exact hC (2 * n)
      _ = C * ‖(q ^ 2) ^ RNotesQseries.triangular n‖ := by ring
  have hd := EntirePochSeries.differentiable_linearPochSeries
    (q ^ 2) (q ^ 4) (firstRightWeight q) (norm_q_four_lt_one q hq)
    (fun K hK => summable_pow_mul_of_norm_le_triangular
      (firstRightWeight q) (q ^ 2) C K hq2 hK hweight)
    (fun K hK => summable_natCast_mul_pow_of_norm_le_triangular
      (firstRightWeight q) (q ^ 2) C K hq2 hK hweight)
  have hseries :
      (fun a : ℂ => firstRightSeries a q) =
        EntirePochSeries.linearPochSeries
          (q ^ 2) (q ^ 4) (firstRightWeight q) := by
    funext a
    apply tsum_congr
    intro n
    unfold firstRightTerm firstRightWeight
      EntirePochSeries.linearPochSeriesTerm
    ring
  rw [hseries]
  exact hd

/-- The odd right source series is entire in `a`. -/
theorem differentiable_secondRightSeries (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (fun a : ℂ => secondRightSeries a q) := by
  have hq2 := norm_q_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  have hweight : ∀ n, ‖secondRightWeight q n‖ ≤
      C * ‖(q ^ 2) ^ RNotesQseries.triangular n‖ := by
    intro n
    rw [secondRightWeight, div_eq_mul_inv, norm_mul]
    calc
      ‖q ^ (4 * n ^ 2 + 4 * n + 1)‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1))⁻¹‖ ≤
        ‖(q ^ 2) ^ RNotesQseries.triangular n‖ * C := by
          gcongr
          · exact norm_fourSqFourPower_le_sqBaseTriangular q hq n
          · exact hC (2 * n + 1)
      _ = C * ‖(q ^ 2) ^ RNotesQseries.triangular n‖ := by ring
  have hd := EntirePochSeries.differentiable_linearPochSeries
    (q ^ 4) (q ^ 4) (secondRightWeight q) (norm_q_four_lt_one q hq)
    (fun K hK => summable_pow_mul_of_norm_le_triangular
      (secondRightWeight q) (q ^ 2) C K hq2 hK hweight)
    (fun K hK => summable_natCast_mul_pow_of_norm_le_triangular
      (secondRightWeight q) (q ^ 2) C K hq2 hK hweight)
  have hseries :
      (fun a : ℂ => secondRightSeries a q) =
        EntirePochSeries.linearPochSeries
          (q ^ 4) (q ^ 4) (secondRightWeight q) := by
    funext a
    apply tsum_congr
    intro n
    unfold secondRightTerm secondRightWeight
      EntirePochSeries.linearPochSeriesTerm
    ring
  rw [hseries]
  exact hd

/-! ## Analytic continuation -/

/-- The entire continuation of the printed left side.  Its outside product
is constant in `a`, while the source series is entire by normal convergence. -/
noncomputable def leftEntireFunction (q a : ℂ) : ℂ :=
  qPochhammerInfinity (q ^ 2) (q ^ 4) * leftSeries a q

/-- The entire continuation of the printed right side.  Euler's parameter
series represents the two varying infinite products without imposing a
spurious bound on `a`. -/
noncomputable def rightEntireFunction (q a : ℂ) : ℂ :=
  Entry_1_4_6.eulerParameterSeries (q ^ 4) (-a) *
      firstRightSeries a q +
    Entry_1_4_6.eulerParameterSeries (q ^ 4) (-a / q ^ 2) *
      secondRightSeries a q

/-- Euler's entire series represents `(a*q⁴;q⁴)∞`. -/
theorem firstProductSeries_eq (q a : ℂ) (hq : chapterDomain q) :
    Entry_1_4_6.eulerParameterSeries (q ^ 4) (-a) =
      qPochhammerInfinity (a * q ^ 4) (q ^ 4) := by
  have h := Entry_1_4_6.eulerParameterSeries_eq_product
    (q ^ 4) (-a) (norm_q_four_lt_one q hq)
  convert h using 1; ring_nf

/-- Away from `q=0`, Euler's entire series with parameter `-a/q²`
represents `(a*q²;q⁴)∞`.  The apparent pole is harmless because analytic
continuation is only needed after the zero-base endpoint was handled
separately. -/
theorem secondProductSeries_eq (q a : ℂ) (hq : chapterDomain q) :
    Entry_1_4_6.eulerParameterSeries (q ^ 4) (-a / q ^ 2) =
      qPochhammerInfinity (a * q ^ 2) (q ^ 4) := by
  have h := Entry_1_4_6.eulerParameterSeries_eq_product
    (q ^ 4) (-a / q ^ 2) (norm_q_four_lt_one q hq)
  convert h using 1 <;> (try rfl)
  field_simp

/-- The continued left side is entire in `a`. -/
theorem differentiable_leftEntireFunction (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (leftEntireFunction q) := by
  first | exact (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4))
        | (have hsimpa_aux := (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4)); simp only [leftEntireFunction, Differentiable] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4)); simp only [leftEntireFunction, Differentiable] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta leftEntireFunction; simpa only [leftEntireFunction, Differentiable] using (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4)))
        | (delta Differentiable; simpa only [leftEntireFunction, Differentiable] using (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4)))
        | simpa only [leftEntireFunction, Differentiable] using (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4))

/-- For fixed nonzero `q`, the continued right side is entire in `a`. -/
theorem differentiable_rightEntireFunction (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (rightEntireFunction q) := by
  have hEuler := Entry_1_4_6.differentiable_eulerParameterSeries
    (q ^ 4) (norm_q_four_lt_one q hq)
  have hfirstProduct : Differentiable ℂ
      (fun a : ℂ => Entry_1_4_6.eulerParameterSeries (q ^ 4) (-a)) := by
    first | exact hEuler.comp differentiable_id.neg
          | (have hsimpa_aux := hEuler.comp differentiable_id.neg; simp only [Function.comp_apply, Differentiable] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hEuler.comp differentiable_id.neg; simp only [Function.comp_apply, Differentiable] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta Function.comp_apply; simpa only [Function.comp_apply, Differentiable] using hEuler.comp differentiable_id.neg)
          | (delta Differentiable; simpa only [Function.comp_apply, Differentiable] using hEuler.comp differentiable_id.neg)
          | simpa only [Function.comp_apply, Differentiable] using hEuler.comp differentiable_id.neg
  have hsecondProduct : Differentiable ℂ
      (fun a : ℂ =>
        Entry_1_4_6.eulerParameterSeries (q ^ 4) (-a / q ^ 2)) := by
    first | exact hEuler.comp (differentiable_id.neg.div_const (q ^ 2))
          | (have hsimpa_aux := hEuler.comp (differentiable_id.neg.div_const (q ^ 2)); simp only [Function.comp_apply, Differentiable] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hEuler.comp (differentiable_id.neg.div_const (q ^ 2)); simp only [Function.comp_apply, Differentiable] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta Function.comp_apply; simpa only [Function.comp_apply, Differentiable] using hEuler.comp (differentiable_id.neg.div_const (q ^ 2)))
          | (delta Differentiable; simpa only [Function.comp_apply, Differentiable] using hEuler.comp (differentiable_id.neg.div_const (q ^ 2)))
          | simpa only [Function.comp_apply, Differentiable] using hEuler.comp (differentiable_id.neg.div_const (q ^ 2))
  exact (hfirstProduct.mul (differentiable_firstRightSeries q hq)).add
    (hsecondProduct.mul (differentiable_secondRightSeries q hq))

/-- The local source derivation gives equality of the two entire functions
throughout a neighborhood of `a=0`. -/
theorem eventually_leftEntireFunction_eq_rightEntireFunction
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ∀ᶠ a in 𝓝[≠] (0 : ℂ),
      leftEntireFunction q a = rightEntireFunction q a := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with a ha
  intro _ha0
  have haNorm : ‖a‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using ha
  have hlocal := localIdentity_of_q_ne_zero a q ⟨hq, haNorm⟩ hq0
  rw [statement] at hlocal
  rw [leftEntireFunction, rightEntireFunction,
    firstProductSeries_eq q a hq,
    secondProductSeries_eq q a hq]
  exact hlocal

/-- The complex identity theorem removes the temporary local restriction
`‖a‖<1` from the source derivation. -/
theorem entireIdentity_of_q_ne_zero (a q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    statement a q := by
  have hleft : AnalyticOnNhd ℂ (leftEntireFunction q) Set.univ :=
    (differentiable_leftEntireFunction q hq).differentiableOn.analyticOnNhd
      isOpen_univ
  have hright : AnalyticOnNhd ℂ (rightEntireFunction q) Set.univ :=
    (differentiable_rightEntireFunction q hq).differentiableOn.analyticOnNhd
      isOpen_univ
  have hfun : leftEntireFunction q = rightEntireFunction q :=
    AnalyticOnNhd.eq_of_frequently_eq hleft hright
      (eventually_leftEntireFunction_eq_rightEntireFunction q hq hq0).frequently
  have ha := congrFun hfun a
  rw [leftEntireFunction, rightEntireFunction,
    firstProductSeries_eq q a hq,
    secondProductSeries_eq q a hq] at ha
  rw [statement]
  exact ha

/-- Entry 1.4.14 on the full printed domain.  The formal proof follows the
source locally—specialized Entry 1.4.13 plus equation (1.4.21)—then uses
normal convergence and the complex identity theorem to cover every complex
parameter `a`. -/
theorem identity (a q : ℂ) (hq : chapterDomain q) :
    statement a q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_q_zero a
  · exact entireIdentity_of_q_ne_zero a q hq hq0

end RNotes.PartII.Chapter01.Entry_1_4_14


