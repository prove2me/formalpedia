-- Prove2me | Definitions.hex_0c.hex_0b.Def_RNotes_PartII_Chapter01_Entry_1_4_15
-- name    : RNotes_PartII_Chapter01_Entry_1_4_15
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:49:29.760834+00:00
-- url     : https://prove2.me/theorems/0c0b9aac-bea2-56fc-922e-497f094b7de6
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_15
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_15` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 59 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_15 of the rnote repository at 163a232e.

import Definitions.hex_2c.hex_1b.Def_RNotes_PartII_Chapter01_Entry_1_4_14

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.15

Andrews--Berndt, Part II, Entry 1.4.15, printed pages 20--21 (one-based
chapter PDF pages 16--17), records Padmavathamma's companion parity identity

    (q²;q⁴)∞ ∑ n≥0 (a*q²;q²)_n q^((n+1)(n+2)/2)/(q;q)_n
      = (a*q⁴;q⁴)∞ ∑ n≥0 (a*q²;q⁴)_n
            q^(4n²+4n+1)/(q²;q²)_(2n)
        + (a*q²;q⁴)∞ ∑ n≥0 (a*q⁴;q⁴)_n
            q^(4n²+8n+4)/(q²;q²)_(2n+1).

The chapter convention is `‖q‖ < 1`, and `a` is arbitrary.  The printed
proof substitutes `q → q²` and `b = -q` in Entry 1.4.13, multiplies by
`q/(1+q)`, and invokes equation (1.4.22), a specialization of the Heine
transformation.  We preserve this architecture.  Equation (1.4.22) is proved
by an absolutely summable double series closely related to the one used for
Entry 1.4.14.  The source calculation gives the identity for `‖a‖ < 1`;
normal convergence and the complex identity theorem then cover every complex
`a`.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_15

open RNotes
open Filter
open scoped Topology

/-! ## Source statement and auxiliary equation (1.4.22) -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The local parameter disk on which Entry 1.4.13 applies directly. -/
def localDomain (a q : ℂ) : Prop :=
  chapterDomain q ∧ ‖a‖ < 1

/-- The `n`th summand on the left of Entry 1.4.15. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n *
      q ^ RNotesQseries.triangular (n + 1) /
    RNotes.Upstream.finiteQPoch q q n

/-- The source-left series before its outside factor `(q²;q⁴)∞`. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The even branch on the right of Entry 1.4.15. -/
noncomputable def firstRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 4) n *
      q ^ (4 * n ^ 2 + 4 * n + 1) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n)

/-- The even right-hand series. -/
noncomputable def firstRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstRightTerm a q n

/-- The odd branch on the right of Entry 1.4.15. -/
noncomputable def secondRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q ^ 4) (q ^ 4) n *
      q ^ (4 * n ^ 2 + 8 * n + 4) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1)

/-- The odd right-hand series. -/
noncomputable def secondRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, secondRightTerm a q n

/-- Entry 1.4.15 exactly as printed. -/
noncomputable def statement (a q : ℂ) : Prop :=
  qPochhammerInfinity (q ^ 2) (q ^ 4) * leftSeries a q =
    qPochhammerInfinity (a * q ^ 4) (q ^ 4) * firstRightSeries a q +
      qPochhammerInfinity (a * q ^ 2) (q ^ 4) * secondRightSeries a q

/-- The auxiliary series on the left of equation (1.4.22). -/
noncomputable def auxiliaryTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (2 * n + 1) /
    (RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n *
      RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1))

/-- The series in equation (1.4.22). -/
noncomputable def auxiliarySeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, auxiliaryTerm a q n

/-- Equation (1.4.22), in the product-multiplied normalization printed by
the source. -/
noncomputable def auxiliaryStatement (a q : ℂ) : Prop :=
  qPochhammerInfinity (-q) (q ^ 2) *
      qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
      qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
      auxiliarySeries a q =
    qPochhammerInfinity (q ^ 2) (q ^ 4) * leftSeries a q

/-! ## Product algebra -/

/-- Squaring the chapter base preserves the open-unit-disk condition. -/
theorem norm_q_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Entry_1_4_14.norm_q_sq_lt_one q hq

/-- The fourth power also lies in the open unit disk. -/
theorem norm_q_four_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 4‖ < 1 :=
  Entry_1_4_14.norm_q_four_lt_one q hq

/-- The two varying products combine to `(a*q²;q²)∞`. -/
theorem product_a_even_odd (a q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) =
      qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
        qPochhammerInfinity (a * q ^ 4) (q ^ 4) :=
  Entry_1_4_14.product_a_even_odd a q hq

/-- The fixed product normalization used in (1.4.22). -/
theorem product_minus_split (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (q ^ 2) (q ^ 4) *
        qPochhammerInfinity (-q) q =
      qPochhammerInfinity (-q) (q ^ 2) :=
  Entry_1_4_14.product_minus_split q hq

/-- The shifted finite parity identity matching the denominator in
equation (1.4.22). -/
theorem finite_auxiliary_denominator (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n *
        RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) =
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (-q) q (2 * n + 1) := by
  have hodd :
      RNotes.Upstream.finiteQPoch (-q) q (2 * n + 1) =
        RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) *
          RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n := by
    rw [RNotes.Upstream.finiteQPoch_succ,
      Entry_1_4_6.finitePoch_even_odd,
      RNotes.Upstream.finiteQPoch_succ]
    rw [← pow_mul]
    ring_nf
  have hmul :
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n =
        RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n := by
    convert Entry_1_4_6.finitePoch_mul_neg (q ^ 2) (q ^ 2) n using 1; ring_nf
  calc
    RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n *
          RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) =
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n) *
          RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) := by
      rw [hmul]
    _ = RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          (RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) *
            RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n) := by ring
    _ = RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q) q (2 * n + 1) := by
      rw [← hodd]

/-! ## A direct proof of equation (1.4.22) -/

/-- The q-binomial argument remains inside its disk on the local domain. -/
theorem norm_aq_sq_lt_one (a q : ℂ) (hlocal : localDomain a q) :
    ‖a * q ^ 2‖ < 1 :=
  Entry_1_4_14.norm_aq_sq_lt_one a q hlocal

/-- The common double-series kernel for (1.4.22).  The extra leading `q`
and Euler parameter `q` shift the column exponent from `triangular m` to
`triangular (m+1)`. -/
noncomputable def auxiliaryDoubleTerm (a q : ℂ) (n m : ℕ) : ℂ :=
  q * qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
    Entry_1_4_6.eulerParameterTerm q q m * (q ^ 2) ^ (n * m)

/-- A row is the Euler series with parameter `q*(q²)^n`. -/
theorem auxiliaryDoubleTerm_eq_rowTerm (a q : ℂ) (n m : ℕ) :
    auxiliaryDoubleTerm a q n m =
      q * qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
        Entry_1_4_6.eulerParameterTerm q (q * (q ^ 2) ^ n) m := by
  unfold auxiliaryDoubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- A column is a q-binomial series with shifted argument
`(a*q²)*(q²)^m`. -/
theorem auxiliaryDoubleTerm_eq_columnTerm (a q : ℂ) (n m : ℕ) :
    auxiliaryDoubleTerm a q n m =
      (q * Entry_1_4_6.eulerParameterTerm q q m) *
        qBinomialTerm 0 (q ^ 2)
          ((a * q ^ 2) * (q ^ 2) ^ m) n := by
  unfold auxiliaryDoubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- The common double series is absolutely summable on the local disk. -/
theorem auxiliaryDoubleTerm_summable (a q : ℂ)
    (hlocal : localDomain a q) :
    Summable (Function.uncurry (auxiliaryDoubleTerm a q)) := by
  have hq2 := norm_q_sq_lt_one q hlocal.1
  have hBinomial :=
    qBinomialSeries_summable 0 (q ^ 2) (a * q ^ 2)
      hq2 (norm_aq_sq_lt_one a q hlocal)
  have hEuler :=
    Entry_1_4_8.eulerParameterSeries_summable q q hlocal.1
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖q‖ * (‖qBinomialTerm 0 (q ^ 2) (a * q ^ 2) p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q q p.2‖)) :=
    (hBinomial.norm.mul_of_nonneg hEuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left ‖q‖
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  rw [Function.uncurry_apply_pair, auxiliaryDoubleTerm,
    norm_mul, norm_mul, norm_mul, norm_pow]
  calc
    ‖q‖ * ‖qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q q m‖ *
          ‖q ^ 2‖ ^ (n * m) ≤
        (‖q‖ * ‖qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q q m‖) * 1 :=
      mul_le_mul_of_nonneg_left hcross (by positivity)
    _ = ‖q‖ *
          (‖qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n‖ *
            ‖Entry_1_4_6.eulerParameterTerm q q m‖) := by ring

/-! ### Row evaluation -/

/-- Euler's product formula evaluates a row as the shifted tail
`q*(-q^(2n+2);q)∞`. -/
theorem auxiliaryRow_eq (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    (∑' m : ℕ, auxiliaryDoubleTerm a q n m) =
      q * qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
        qPochhammerInfinity (-q ^ (2 * n + 2)) q := by
  calc
    (∑' m : ℕ, auxiliaryDoubleTerm a q n m) =
        ∑' m : ℕ,
          q * qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
            Entry_1_4_6.eulerParameterTerm q (q * (q ^ 2) ^ n) m :=
      tsum_congr (auxiliaryDoubleTerm_eq_rowTerm a q n)
    _ = q * qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
          Entry_1_4_6.eulerParameterSeries q (q * (q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = q * qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
          qPochhammerInfinity (-(q * (q ^ 2) ^ n) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q (q * (q ^ 2) ^ n) hq]
    _ = q * qBinomialTerm 0 (q ^ 2) (a * q ^ 2) n *
          qPochhammerInfinity (-q ^ (2 * n + 2)) q := by
      congr 2
      rw [← pow_mul, pow_add]
      ring

/-- Multiplying an auxiliary term by `(-q;q)∞` gives one row of the
common double series. -/
theorem auxiliaryProductTerm_eq_row (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    qPochhammerInfinity (-q) q * auxiliaryTerm a q n =
      ∑' m : ℕ, auxiliaryDoubleTerm a q n m := by
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-q) q hq (2 * n + 1)
  have hshift : (-q) * q ^ (2 * n + 1) = -q ^ (2 * n + 2) := by
    rw [pow_add]
    ring
  rw [hshift] at hsplit
  have hq2 := norm_q_sq_lt_one q hq
  have hq4 := norm_q_four_lt_one q hq
  have hdenQ2 := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hdenNeg :=
    Entry_1_4_6.denominatorAdmissible_of_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq (2 * n + 1)
  have hdenQ4 := finiteEulerPochhammer_ne_zero (q ^ 4) hq4 n
  have hdenNeg2 :=
    Entry_1_4_6.denominatorAdmissible_of_norm_lt_one
      (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2 (n + 1)
  rw [auxiliaryRow_eq a q n hq, hsplit]
  unfold auxiliaryTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter,
    finite_auxiliary_denominator q n]
  field_simp [hdenQ2, hdenNeg, hdenQ4, hdenNeg2]
  rw [mul_pow, ← pow_mul]
  ring

/-! ### Column evaluation -/

/-- Every column argument remains inside the q-binomial disk. -/
theorem norm_auxiliaryColumn_lt_one (a q : ℂ)
    (hlocal : localDomain a q) (m : ℕ) :
    ‖(a * q ^ 2) * (q ^ 2) ^ m‖ < 1 :=
  Entry_1_4_14.norm_auxiliaryColumn_lt_one a q hlocal m

/-- A column is the q-binomial series with its shifted argument. -/
theorem auxiliaryColumn_eq (a q : ℂ) (m : ℕ) :
    (∑' n : ℕ, auxiliaryDoubleTerm a q n m) =
      (q * Entry_1_4_6.eulerParameterTerm q q m) *
        qBinomialSeries 0 (q ^ 2)
          ((a * q ^ 2) * (q ^ 2) ^ m) := by
  calc
    (∑' n : ℕ, auxiliaryDoubleTerm a q n m) =
        ∑' n : ℕ,
          (q * Entry_1_4_6.eulerParameterTerm q q m) *
            qBinomialTerm 0 (q ^ 2)
              ((a * q ^ 2) * (q ^ 2) ^ m) n :=
      tsum_congr fun n => auxiliaryDoubleTerm_eq_columnTerm a q n m
    _ = (q * Entry_1_4_6.eulerParameterTerm q q m) *
          qBinomialSeries 0 (q ^ 2)
            ((a * q ^ 2) * (q ^ 2) ^ m) := by
      rw [qBinomialSeries, tsum_mul_left]

/-- Multiplying a column by `(a*q²;q²)∞` cancels the q-binomial tail and
leaves the `m`th left summand with exponent `triangular (m+1)`. -/
theorem aProduct_mul_auxiliaryColumn (a q : ℂ) (m : ℕ)
    (hlocal : localDomain a q) :
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
        (∑' n : ℕ, auxiliaryDoubleTerm a q n m) =
      leftTerm a q m := by
  have hq2 := norm_q_sq_lt_one q hlocal.1
  have hz := norm_auxiliaryColumn_lt_one a q hlocal m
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
  calc
    RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
          qPochhammerInfinity ((a * q ^ 2) * (q ^ 2) ^ m) (q ^ 2) *
          (q * (q ^ m * q ^ RNotesQseries.triangular m /
              RNotes.Upstream.finiteQPoch q q m) *
            qBinomialSeries 0 (q ^ 2)
              ((a * q ^ 2) * (q ^ 2) ^ m)) =
        RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
          (q * (q ^ m * q ^ RNotesQseries.triangular m /
              RNotes.Upstream.finiteQPoch q q m)) *
          (qPochhammerInfinity
              ((a * q ^ 2) * (q ^ 2) ^ m) (q ^ 2) *
            qBinomialSeries 0 (q ^ 2)
              ((a * q ^ 2) * (q ^ 2) ^ m)) := by ring
    _ = RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
          (q * (q ^ m * q ^ RNotesQseries.triangular m /
              RNotes.Upstream.finiteQPoch q q m)) := by
      rw [hbinomial, mul_one]
    _ = RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) m *
          q ^ RNotesQseries.triangular (m + 1) /
            RNotes.Upstream.finiteQPoch q q m := by
      rw [RNotesQseries.triangular_succ, pow_add]
      have hpow : q ^ m.succ = q ^ m * q := by
        exact pow_succ q m
      rw [hpow]
      ring

/-! ### Assembly of equation (1.4.22) -/

/-- Summing the common double series in opposite orders gives the raw
identity before the two product normalizations. -/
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

/-- Equation (1.4.22) in the source's exact product normalization. -/
theorem auxiliaryIdentity (a q : ℂ) (hlocal : localDomain a q) :
    auxiliaryStatement a q := by
  have hraw := auxiliaryIdentity_raw a q hlocal
  have haSplit := product_a_even_odd a q hlocal.1
  have hnegSplit := product_minus_split q hlocal.1
  rw [auxiliaryStatement]
  calc
    qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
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

/-! ## Specialization of Entry 1.4.13 -/

/-- The denominator `(b*q²;q²)_n` is regular after `b=-q`. -/
theorem specializedDenominatorAdmissible (q : ℂ)
    (hq : chapterDomain q) :
    Entry_1_4_13.DenominatorAdmissible (-q) (q ^ 2) := by
  intro n
  have hq2 := norm_q_sq_lt_one q hq
  have hq3 : ‖-q ^ 3‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  convert Entry_1_4_6.denominatorAdmissible_of_norm_lt_one
    (-q ^ 3) (q ^ 2) hq3 hq2 n using 1; ring_nf

/-- Removing the first factor from `(-q;q²)_(n+1)` gives the specialized
Entry 1.4.13 denominator. -/
theorem finite_minus_shift (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) =
      (1 + q) * RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ (-q) (q ^ 2) (n + 1),
        RNotes.Upstream.finiteQPoch_succ (-q ^ 3) (q ^ 2) n, ih]
      rw [pow_succ]
      ring

/-- The analogous infinite-product first-factor split. -/
theorem infinite_minus_shift (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-q) (q ^ 2) =
      (1 + q) * qPochhammerInfinity (-q ^ 3) (q ^ 2) := by
  have h := qPochhammerInfinity_eq_finite_mul_shift
    (-q) (q ^ 2) (norm_q_sq_lt_one q hq) 1
  calc
    qPochhammerInfinity (-q) (q ^ 2) =
        RNotes.Upstream.finiteQPoch (-q) (q ^ 2) 1 *
          qPochhammerInfinity ((-q) * (q ^ 2) ^ 1) (q ^ 2) := h
    _ = (1 + q) * qPochhammerInfinity (-q ^ 3) (q ^ 2) := by
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one]
      ring_nf

/-- The factor `1+q` is nonzero inside the open unit disk. -/
theorem one_add_q_ne_zero (q : ℂ) (hq : chapterDomain q) :
    1 + q ≠ 0 := by
  intro h
  have : q = -1 := by linear_combination h
  subst q
  norm_num [chapterDomain, Complex.norm_real] at hq

/-- Multiplication by `q/(1+q)` converts the specialized source-left term
to the term in equation (1.4.22). -/
theorem specializedLeftTerm_scaled (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    q / (1 + q) * Entry_1_4_13.leftTerm a (-q) (q ^ 2) n =
      auxiliaryTerm a q n := by
  have hq2 := norm_q_sq_lt_one q hq
  have hq4 := norm_q_four_lt_one q hq
  have hq3 : ‖-q ^ 3‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hdenQ4 := finiteEulerPochhammer_ne_zero (q ^ 4) hq4 n
  have hdenNeg3 := Entry_1_4_6.denominatorAdmissible_of_norm_lt_one
    (-q ^ 3) (q ^ 2) hq3 hq2 n
  unfold Entry_1_4_13.leftTerm auxiliaryTerm
  rw [show (-q) * q ^ 2 = -q ^ 3 by ring,
    finite_minus_shift q n]
  field_simp [one_add_q_ne_zero q hq, hdenQ4, hdenNeg3]
  rw [mul_pow, ← pow_mul]
  ring

/-- The scaled specialized source-left series is the auxiliary series. -/
theorem specializedLeftSeries_scaled (a q : ℂ) (hq : chapterDomain q) :
    q / (1 + q) * Entry_1_4_13.leftSeries a (-q) (q ^ 2) =
      auxiliarySeries a q := by
  rw [Entry_1_4_13.leftSeries, auxiliarySeries, ← tsum_mul_left]
  exact tsum_congr fun n => specializedLeftTerm_scaled a q n hq

/-- Combining the finite and infinite first-factor cancellations gives the
product-weighted bridge used in the cross-multiplied specialization. -/
theorem specializedAuxiliaryProduct_eq (a q : ℂ)
    (hq : chapterDomain q) :
    qPochhammerInfinity (-q) (q ^ 2) * auxiliarySeries a q =
      q * qPochhammerInfinity (-q ^ 3) (q ^ 2) *
        Entry_1_4_13.leftSeries a (-q) (q ^ 2) := by
  rw [← specializedLeftSeries_scaled a q hq,
    infinite_minus_shift q hq]
  field_simp [one_add_q_ne_zero q hq]

/-- The even specialized monomial becomes the first right exponent after
multiplication by the source factor `q`. -/
theorem specializedEvenMonomial (q : ℂ) (n : ℕ) :
    q * ((-q) ^ (2 * n) *
      (q ^ 2) ^ (2 * n ^ 2 + n)) =
        q ^ (4 * n ^ 2 + 4 * n + 1) := by
  rw [(by simp : Even (2 * n)).neg_pow, ← pow_mul]
  calc
    q * (q ^ (2 * n) * q ^ (2 * (2 * n ^ 2 + n))) =
        q ^ (1 + (2 * n + 2 * (2 * n ^ 2 + n))) := by
      rw [← pow_add]
      simpa only [pow_one] using
        (pow_add q 1 (2 * n + 2 * (2 * n ^ 2 + n))).symm
    _ = q ^ (4 * n ^ 2 + 4 * n + 1) := by
      congr 1
      ring

/-- The odd specialized monomial carries the sign that cancels the
subtraction in Entry 1.4.13. -/
theorem specializedOddMonomial (q : ℂ) (n : ℕ) :
    q * ((-q) ^ (2 * n + 1) *
      (q ^ 2) ^ (2 * n ^ 2 + 3 * n + 1)) =
        -(q ^ (4 * n ^ 2 + 8 * n + 4)) := by
  rw [(by simp : Odd (2 * n + 1)).neg_pow, ← pow_mul]
  calc
    q * (-q ^ (2 * n + 1) *
          q ^ (2 * (2 * n ^ 2 + 3 * n + 1))) =
        -(q * (q ^ (2 * n + 1) *
          q ^ (2 * (2 * n ^ 2 + 3 * n + 1)))) := by ring
    _ = -(q ^ (1 + ((2 * n + 1) +
          2 * (2 * n ^ 2 + 3 * n + 1)))) := by
      congr 1
      rw [← pow_add]
      simpa only [pow_one] using
        (pow_add q 1
          (2 * n + 1 + 2 * (2 * n ^ 2 + 3 * n + 1))).symm
    _ = -(q ^ (4 * n ^ 2 + 8 * n + 4)) := by
      congr 2
      ring

/-- The scaled even branch of specialized Entry 1.4.13 is the first source
branch of Entry 1.4.15. -/
theorem specializedFirstRightTerm_eq (a q : ℂ) (n : ℕ) :
    q * Entry_1_4_13.firstRightTerm a (-q) (q ^ 2) n =
      firstRightTerm a q n := by
  unfold Entry_1_4_13.firstRightTerm firstRightTerm
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring]
  rw [show q *
      (RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 4) n *
        (-q) ^ (2 * n) * (q ^ 2) ^ (2 * n ^ 2 + n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n)) =
      RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 4) n *
        (q * ((-q) ^ (2 * n) *
          (q ^ 2) ^ (2 * n ^ 2 + n))) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) by ring,
    specializedEvenMonomial q n]

/-- The scaled odd branch is minus the second source branch. -/
theorem specializedSecondRightTerm_eq (a q : ℂ) (n : ℕ) :
    q * Entry_1_4_13.secondRightTerm a (-q) (q ^ 2) n =
      -secondRightTerm a q n := by
  unfold Entry_1_4_13.secondRightTerm secondRightTerm
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring]
  rw [show q *
      (RNotes.Upstream.finiteQPoch (a * q ^ 4) (q ^ 4) n *
        (-q) ^ (2 * n + 1) *
          (q ^ 2) ^ (2 * n ^ 2 + 3 * n + 1) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1)) =
      RNotes.Upstream.finiteQPoch (a * q ^ 4) (q ^ 4) n *
        (q * ((-q) ^ (2 * n + 1) *
          (q ^ 2) ^ (2 * n ^ 2 + 3 * n + 1))) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1) by ring,
    specializedOddMonomial q n]
  ring

/-- The scaled specialized even series agrees with the first right series. -/
theorem specializedFirstRightSeries_eq (a q : ℂ) :
    q * Entry_1_4_13.firstRightSeries a (-q) (q ^ 2) =
      firstRightSeries a q := by
  rw [Entry_1_4_13.firstRightSeries, firstRightSeries, ← tsum_mul_left]
  exact tsum_congr fun n => specializedFirstRightTerm_eq a q n

/-- The scaled specialized odd series is the negative second right series. -/
theorem specializedSecondRightSeries_eq (a q : ℂ) :
    q * Entry_1_4_13.secondRightSeries a (-q) (q ^ 2) =
      -secondRightSeries a q := by
  rw [Entry_1_4_13.secondRightSeries, secondRightSeries,
    ← tsum_mul_left, ← tsum_neg]
  exact tsum_congr fun n => specializedSecondRightTerm_eq a q n

/-- Entry 1.4.13 after `q→q²`, `b=-q`, and multiplication by `q`, with
the auxiliary left side written in the source normalization. -/
theorem specializedParityIdentity (a q : ℂ) (hlocal : localDomain a q) :
    qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
        qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
        auxiliarySeries a q =
      qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          firstRightSeries a q +
        qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          secondRightSeries a q := by
  have hsource13 : Entry_1_4_13.sourceDomain a (q ^ 2) :=
    ⟨norm_q_sq_lt_one q hlocal.1, hlocal.2⟩
  have hden := specializedDenominatorAdmissible q hlocal.1
  have hbridge := Entry_1_4_13.relationToSource
    a (-q) (q ^ 2) hsource13 hden
  have hcorrected := Entry_1_4_13.crossMultiplied
    a (-q) (q ^ 2) hsource13
  rw [Entry_1_4_13.crossMultipliedStatement] at hcorrected
  rw [show (-q) * q ^ 2 = -q ^ 3 by ring] at hbridge
  rw [← hbridge] at hcorrected
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring,
    show a * q ^ 2 = a * (q ^ 2) by ring] at hcorrected
  calc
    qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          auxiliarySeries a q =
        qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          (qPochhammerInfinity (-q) (q ^ 2) *
            auxiliarySeries a q) := by ring
    _ = qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          (q * qPochhammerInfinity (-q ^ 3) (q ^ 2) *
            Entry_1_4_13.leftSeries a (-q) (q ^ 2)) := by
      rw [specializedAuxiliaryProduct_eq a q hlocal.1]
    _ = q * (qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          (qPochhammerInfinity (-q ^ 3) (q ^ 2) *
            Entry_1_4_13.leftSeries a (-q) (q ^ 2))) := by ring
    _ = q *
        (qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
            Entry_1_4_13.firstRightSeries a (-q) (q ^ 2) -
          qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
            Entry_1_4_13.secondRightSeries a (-q) (q ^ 2)) := by
      rw [hcorrected]
    _ = qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          (q * Entry_1_4_13.firstRightSeries a (-q) (q ^ 2)) -
        qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          (q * Entry_1_4_13.secondRightSeries a (-q) (q ^ 2)) := by ring
    _ = qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          firstRightSeries a q -
        qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          (-secondRightSeries a q) := by
      rw [specializedFirstRightSeries_eq,
        specializedSecondRightSeries_eq]
    _ = qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          firstRightSeries a q +
        qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          secondRightSeries a q := by ring

/-! ## Local source identity -/

/-- On `‖a‖<1`, the specialized parity identity and equation (1.4.22)
prove the printed formula. -/
theorem localIdentity (a q : ℂ) (hlocal : localDomain a q) :
    statement a q := by
  have haux := auxiliaryIdentity a q hlocal
  have hparity := specializedParityIdentity a q hlocal
  rw [auxiliaryStatement] at haux
  rw [statement]
  have hparity' :
      qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
          auxiliarySeries a q =
        qPochhammerInfinity (a * q ^ 4) (q ^ 4) *
            firstRightSeries a q +
          qPochhammerInfinity (a * q ^ 2) (q ^ 4) *
            secondRightSeries a q := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hparity
  exact haux.symm.trans hparity'

/-! ## Entire dependence on the parameter -/

/-- The fixed coefficient multiplying `(a*q²;q²)_n` in the left series. -/
noncomputable def leftWeight (q : ℂ) (n : ℕ) : ℂ :=
  q ^ RNotesQseries.triangular (n + 1) /
    RNotes.Upstream.finiteQPoch q q n

/-- The fixed coefficient in the even right branch. -/
noncomputable def firstRightWeight (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (4 * n ^ 2 + 4 * n + 1) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n)

/-- The fixed coefficient in the odd right branch. -/
noncomputable def secondRightWeight (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (4 * n ^ 2 + 8 * n + 4) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1)

/-- Shifting the triangular exponent by one only decreases its norm inside
the unit disk. -/
theorem norm_triangular_succ_le_triangular (q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    ‖q ^ RNotesQseries.triangular (n + 1)‖ ≤
      ‖q ^ RNotesQseries.triangular n‖ := by
  rw [norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
    (by rw [RNotesQseries.triangular_succ]; omega)

/-- The final shifted quadratic tail is bounded by a triangular tail with
base `q²`. -/
theorem norm_fourSqEightPower_le_sqBaseTriangular (q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    ‖q ^ (4 * n ^ 2 + 8 * n + 4)‖ ≤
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
      ‖q ^ RNotesQseries.triangular (n + 1)‖ *
          ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤
        ‖q ^ RNotesQseries.triangular n‖ * C := by
          gcongr
          · exact norm_triangular_succ_le_triangular q hq n
          · exact hC n
      _ = C * ‖q ^ RNotesQseries.triangular n‖ := by ring
  have hd := EntirePochSeries.differentiable_linearPochSeries
    (q ^ 2) (q ^ 2) (leftWeight q) (norm_q_sq_lt_one q hq)
    (fun K hK => Entry_1_4_14.summable_pow_mul_of_norm_le_triangular
      (leftWeight q) q C K hq hK hweight)
    (fun K hK =>
      Entry_1_4_14.summable_natCast_mul_pow_of_norm_le_triangular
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
      ‖q ^ (4 * n ^ 2 + 4 * n + 1)‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n))⁻¹‖ ≤
        ‖(q ^ 2) ^ RNotesQseries.triangular n‖ * C := by
          gcongr
          · exact Entry_1_4_14.norm_fourSqFourPower_le_sqBaseTriangular
              q hq n
          · exact hC (2 * n)
      _ = C * ‖(q ^ 2) ^ RNotesQseries.triangular n‖ := by ring
  have hd := EntirePochSeries.differentiable_linearPochSeries
    (q ^ 2) (q ^ 4) (firstRightWeight q) (norm_q_four_lt_one q hq)
    (fun K hK => Entry_1_4_14.summable_pow_mul_of_norm_le_triangular
      (firstRightWeight q) (q ^ 2) C K hq2 hK hweight)
    (fun K hK =>
      Entry_1_4_14.summable_natCast_mul_pow_of_norm_le_triangular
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
      ‖q ^ (4 * n ^ 2 + 8 * n + 4)‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1))⁻¹‖ ≤
        ‖(q ^ 2) ^ RNotesQseries.triangular n‖ * C := by
          gcongr
          · exact norm_fourSqEightPower_le_sqBaseTriangular q hq n
          · exact hC (2 * n + 1)
      _ = C * ‖(q ^ 2) ^ RNotesQseries.triangular n‖ := by ring
  have hd := EntirePochSeries.differentiable_linearPochSeries
    (q ^ 4) (q ^ 4) (secondRightWeight q) (norm_q_four_lt_one q hq)
    (fun K hK => Entry_1_4_14.summable_pow_mul_of_norm_le_triangular
      (secondRightWeight q) (q ^ 2) C K hq2 hK hweight)
    (fun K hK =>
      Entry_1_4_14.summable_natCast_mul_pow_of_norm_le_triangular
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

/-- The entire continuation of the printed left side. -/
noncomputable def leftEntireFunction (q a : ℂ) : ℂ :=
  qPochhammerInfinity (q ^ 2) (q ^ 4) * leftSeries a q

/-- Euler parameter series replace the two varying products on the right. -/
noncomputable def rightEntireFunction (q a : ℂ) : ℂ :=
  Entry_1_4_6.eulerParameterSeries (q ^ 4) (-a) *
      firstRightSeries a q +
    Entry_1_4_6.eulerParameterSeries (q ^ 4) (-a / q ^ 2) *
      secondRightSeries a q

/-- The continued left side is entire in `a`. -/
theorem differentiable_leftEntireFunction (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (leftEntireFunction q) := by
  first | exact (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4))
        | (have hsimpa_aux := (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4)); simp only [leftEntireFunction, Differentiable] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4)); simp only [leftEntireFunction, Differentiable] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta leftEntireFunction; simpa only [leftEntireFunction, Differentiable] using (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4)))
        | (delta Differentiable; simpa only [leftEntireFunction, Differentiable] using (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4)))
        | simpa only [leftEntireFunction, Differentiable] using (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity (q ^ 2) (q ^ 4))

/-- The continued right side is entire in `a`. -/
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

/-- The local source proof gives equality of the entire functions on a
punctured neighborhood of zero, as required by the identity theorem. -/
theorem eventually_leftEntireFunction_eq_rightEntireFunction
    (q : ℂ) (hq : chapterDomain q) :
    ∀ᶠ a in 𝓝[≠] (0 : ℂ),
      leftEntireFunction q a = rightEntireFunction q a := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with a ha
  intro _ha0
  have haNorm : ‖a‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using ha
  have hlocal := localIdentity a q ⟨hq, haNorm⟩
  rw [statement] at hlocal
  rw [leftEntireFunction, rightEntireFunction,
    Entry_1_4_14.firstProductSeries_eq q a hq,
    Entry_1_4_14.secondProductSeries_eq q a hq]
  exact hlocal

/-- The complex identity theorem removes the temporary bound `‖a‖<1`. -/
theorem entireIdentity (a q : ℂ) (hq : chapterDomain q) :
    statement a q := by
  have hleft : AnalyticOnNhd ℂ (leftEntireFunction q) Set.univ :=
    (differentiable_leftEntireFunction q hq).differentiableOn.analyticOnNhd
      isOpen_univ
  have hright : AnalyticOnNhd ℂ (rightEntireFunction q) Set.univ :=
    (differentiable_rightEntireFunction q hq).differentiableOn.analyticOnNhd
      isOpen_univ
  have hfun : leftEntireFunction q = rightEntireFunction q :=
    AnalyticOnNhd.eq_of_frequently_eq hleft hright
      (eventually_leftEntireFunction_eq_rightEntireFunction q hq).frequently
  have ha := congrFun hfun a
  rw [leftEntireFunction, rightEntireFunction,
    Entry_1_4_14.firstProductSeries_eq q a hq,
    Entry_1_4_14.secondProductSeries_eq q a hq] at ha
  rw [statement]
  exact ha

/-- Entry 1.4.15 on the full printed domain. -/
theorem identity (a q : ℂ) (hq : chapterDomain q) :
    statement a q :=
  entireIdentity a q hq

end RNotes.PartII.Chapter01.Entry_1_4_15


