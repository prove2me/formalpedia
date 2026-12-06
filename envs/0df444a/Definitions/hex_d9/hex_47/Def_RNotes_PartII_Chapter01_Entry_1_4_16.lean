-- Prove2me | Definitions.hex_d9.hex_47.Def_RNotes_PartII_Chapter01_Entry_1_4_16
-- name    : RNotes_PartII_Chapter01_Entry_1_4_16
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:51:53.202063+00:00
-- url     : https://prove2.me/theorems/d9476602-7736-503c-b655-625ab6782fe9
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_16
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_16` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 56 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_16 of the rnote repository at 163a232e.

import Definitions.hex_0c.hex_0b.Def_RNotes_PartII_Chapter01_Entry_1_4_15

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.16

Andrews--Berndt, Part II, Entry 1.4.16, printed page 21 (one-based chapter
PDF page 17), records the parity identity

    (q;q²)∞ ∑ n≥0 (-1)^n (a*q;q)_(2n) q^(n(n+1))/(q²;q²)_n
      = (a*q²;q²)∞ ∑ n≥0 (a*q;q²)_n
            q^(2n²+n)/(q;q)_(2n)
        - (a*q;q²)∞ ∑ n≥0 (a*q²;q²)_n
            q^(2n²+3n+1)/(q;q)_(2n+1).

The chapter convention is `‖q‖ < 1`, and `a` is arbitrary.  The source
sets `b=1` in Entry 1.4.13 and reduces the result to equation (1.4.23),
obtained there as a limit of the q-Gauss summation.  We prove (1.4.23)
directly by an absolutely summable double series.  Row evaluation uses
Euler's product series with base `q²`; column evaluation uses the q-binomial
theorem with base `q`.  This gives the source identity first for `‖a‖ < 1`.
Normal convergence and the complex identity theorem then remove that
temporary bound.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_16

open RNotes
open Filter
open scoped Topology

/-! ## Source statement and auxiliary equation (1.4.23) -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The local parameter disk on which Entry 1.4.13 applies directly. -/
def localDomain (a q : ℂ) : Prop :=
  chapterDomain q ∧ ‖a‖ < 1

/-- The `n`th summand on the left of Entry 1.4.16. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      RNotes.Upstream.finiteQPoch (a * q) q (2 * n) *
      q ^ (n * (n + 1)) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The source-left series before its outside factor `(q;q²)∞`. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The even branch on the right of Entry 1.4.16. -/
noncomputable def firstRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n *
      q ^ (2 * n ^ 2 + n) /
    RNotes.Upstream.finiteQPoch q q (2 * n)

/-- The even right-hand series. -/
noncomputable def firstRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstRightTerm a q n

/-- The odd branch on the right of Entry 1.4.16. -/
noncomputable def secondRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n *
      q ^ (2 * n ^ 2 + 3 * n + 1) /
    RNotes.Upstream.finiteQPoch q q (2 * n + 1)

/-- The odd right-hand series. -/
noncomputable def secondRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, secondRightTerm a q n

/-- Entry 1.4.16 exactly as printed. -/
noncomputable def statement (a q : ℂ) : Prop :=
  qPochhammerInfinity q (q ^ 2) * leftSeries a q =
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) * firstRightSeries a q -
      qPochhammerInfinity (a * q) (q ^ 2) * secondRightSeries a q

/-- The summand on the left of the source's equation (1.4.23). -/
noncomputable def auxiliaryTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (a * q) ^ n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch q q n)

/-- The series in equation (1.4.23). -/
noncomputable def auxiliarySeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, auxiliaryTerm a q n

/-- Equation (1.4.23), in the product-multiplied normalization printed by
the source. -/
noncomputable def auxiliaryStatement (a q : ℂ) : Prop :=
  qPochhammerInfinity q q *
      qPochhammerInfinity (a * q) (q ^ 2) *
      qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
      auxiliarySeries a q =
    qPochhammerInfinity q (q ^ 2) * leftSeries a q

/-! ## Product algebra and convergence data -/

/-- Squaring the chapter base preserves the open-unit-disk condition. -/
theorem norm_q_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Entry_1_4_14.norm_q_sq_lt_one q hq

/-- The local hypotheses put `a*q` inside the q-binomial disk. -/
theorem norm_aq_lt_one (a q : ℂ) (hlocal : localDomain a q) :
    ‖a * q‖ < 1 := by
  rw [norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left
    (norm_nonneg a) hlocal.2 hlocal.1.le

/-- The two parity products combine to `(a*q;q)∞`. -/
theorem product_a_even_odd (a q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (a * q) q =
      qPochhammerInfinity (a * q) (q ^ 2) *
        qPochhammerInfinity (a * q ^ 2) (q ^ 2) := by
  have h := qPochhammerInfinity_even_odd (a * q) q hq
  convert h using 1 <;> (try rfl)
  ring_nf

/-- The Euler product also splits into its odd and even factors. -/
theorem product_q_even_odd (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q q =
      qPochhammerInfinity q (q ^ 2) *
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  convert qPochhammerInfinity_even_odd q q hq using 1 <;> (try rfl)
  ring_nf

/-! ## A direct double-series proof of equation (1.4.23) -/

/-- The common double-series kernel.  The first index belongs to the
q-binomial series with base `q`; the second belongs to Euler's series with
base `q²`. -/
noncomputable def auxiliaryDoubleTerm (a q : ℂ) (m n : ℕ) : ℂ :=
  qBinomialTerm 0 q (a * q) m *
    Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1) n *
    (q ^ 2) ^ (m * n)

/-- For fixed `m`, the second index is Euler's series with parameter
`-(q²)^m`. -/
theorem auxiliaryDoubleTerm_eq_rowTerm (a q : ℂ) (m n : ℕ) :
    auxiliaryDoubleTerm a q m n =
      qBinomialTerm 0 q (a * q) m *
        Entry_1_4_6.eulerParameterTerm
          (q ^ 2) (-((q ^ 2) ^ m)) n := by
  unfold auxiliaryDoubleTerm Entry_1_4_6.eulerParameterTerm
  rw [show -((q ^ 2) ^ m) = (-1 : ℂ) * (q ^ 2) ^ m by ring,
    mul_pow, ← pow_mul]
  ring

/-- For fixed `n`, the first index is the q-binomial series at the shifted
argument `(a*q)*(q²)^n`. -/
theorem auxiliaryDoubleTerm_eq_columnTerm (a q : ℂ) (m n : ℕ) :
    auxiliaryDoubleTerm a q m n =
      Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1) n *
        qBinomialTerm 0 q ((a * q) * (q ^ 2) ^ n) m := by
  unfold auxiliaryDoubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- The common double series is absolutely summable on the local disk. -/
theorem auxiliaryDoubleTerm_summable (a q : ℂ)
    (hlocal : localDomain a q) :
    Summable (Function.uncurry (auxiliaryDoubleTerm a q)) := by
  have hBinomial :=
    qBinomialSeries_summable 0 q (a * q)
      hlocal.1 (norm_aq_lt_one a q hlocal)
  have hEuler :=
    Entry_1_4_8.eulerParameterSeries_summable
      (q ^ 2) (-1) (norm_q_sq_lt_one q hlocal.1)
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖qBinomialTerm 0 q (a * q) p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1) p.2‖) :=
    hBinomial.norm.mul_of_nonneg hEuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨m, n⟩
  have hcross : ‖q ^ 2‖ ^ (m * n) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) (norm_q_sq_lt_one q hlocal.1).le
  rw [Function.uncurry_apply_pair, auxiliaryDoubleTerm,
    norm_mul, norm_mul, norm_pow]
  simpa using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg
        (norm_nonneg (qBinomialTerm 0 q (a * q) m))
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1) n))))

/-! ### Row evaluation -/

/-- Euler's product formula evaluates a row as the even shifted tail
`((q²)^(m+1);q²)∞`. -/
theorem auxiliaryRow_eq (a q : ℂ) (m : ℕ)
    (hq : chapterDomain q) :
    (∑' n : ℕ, auxiliaryDoubleTerm a q m n) =
      qBinomialTerm 0 q (a * q) m *
        qPochhammerInfinity ((q ^ 2) ^ (m + 1)) (q ^ 2) := by
  calc
    (∑' n : ℕ, auxiliaryDoubleTerm a q m n) =
        ∑' n : ℕ,
          qBinomialTerm 0 q (a * q) m *
            Entry_1_4_6.eulerParameterTerm
              (q ^ 2) (-((q ^ 2) ^ m)) n :=
      tsum_congr (auxiliaryDoubleTerm_eq_rowTerm a q m)
    _ = qBinomialTerm 0 q (a * q) m *
          Entry_1_4_6.eulerParameterSeries
            (q ^ 2) (-((q ^ 2) ^ m)) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 q (a * q) m *
          qPochhammerInfinity
            (-(-((q ^ 2) ^ m)) * (q ^ 2)) (q ^ 2) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) (-((q ^ 2) ^ m)) (norm_q_sq_lt_one q hq)]
    _ = qBinomialTerm 0 q (a * q) m *
          qPochhammerInfinity ((q ^ 2) ^ (m + 1)) (q ^ 2) := by
      congr 2
      rw [pow_succ]
      ring

/-- After multiplication by `(q;q²)∞`, a row becomes the `m`th
auxiliary term multiplied by `(q;q)∞`. -/
theorem oddProduct_mul_auxiliaryRow (a q : ℂ) (m : ℕ)
    (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) *
        (∑' n : ℕ, auxiliaryDoubleTerm a q m n) =
      qPochhammerInfinity q q * auxiliaryTerm a q m := by
  have hq2 := norm_q_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (q ^ 2) (q ^ 2) hq2 m
  have hparameter : (q ^ 2) * (q ^ 2) ^ m = (q ^ 2) ^ (m + 1) := by
    rw [pow_succ]
    ring
  rw [hparameter] at hsplit
  have hparity := product_q_even_odd q hq
  have hdenQ := finiteEulerPochhammer_ne_zero q hq m
  have hdenQ2 := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 m
  rw [auxiliaryRow_eq a q m hq, hparity, hsplit]
  unfold auxiliaryTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  field_simp [hdenQ, hdenQ2]

/-! ### Column evaluation -/

/-- Every column argument remains inside the q-binomial disk. -/
theorem norm_auxiliaryColumn_lt_one (a q : ℂ)
    (hlocal : localDomain a q) (n : ℕ) :
    ‖(a * q) * (q ^ 2) ^ n‖ < 1 := by
  rw [norm_mul]
  have hpow : ‖(q ^ 2) ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg (q ^ 2))
      (norm_q_sq_lt_one q hlocal.1).le
  exact mul_lt_one_of_nonneg_of_lt_one_left
    (norm_nonneg (a * q)) (norm_aq_lt_one a q hlocal) hpow

/-- A column is the q-binomial series with its shifted argument. -/
theorem auxiliaryColumn_eq (a q : ℂ) (n : ℕ) :
    (∑' m : ℕ, auxiliaryDoubleTerm a q m n) =
      Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1) n *
        qBinomialSeries 0 q ((a * q) * (q ^ 2) ^ n) := by
  calc
    (∑' m : ℕ, auxiliaryDoubleTerm a q m n) =
        ∑' m : ℕ,
          Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1) n *
            qBinomialTerm 0 q ((a * q) * (q ^ 2) ^ n) m :=
      tsum_congr fun m => auxiliaryDoubleTerm_eq_columnTerm a q m n
    _ = Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1) n *
          qBinomialSeries 0 q ((a * q) * (q ^ 2) ^ n) := by
      rw [qBinomialSeries, tsum_mul_left]

/-- Multiplying a column by `(a*q;q)∞` cancels the q-binomial tail and
leaves the `n`th left summand. -/
theorem aProduct_mul_auxiliaryColumn (a q : ℂ) (n : ℕ)
    (hlocal : localDomain a q) :
    qPochhammerInfinity (a * q) q *
        (∑' m : ℕ, auxiliaryDoubleTerm a q m n) =
      leftTerm a q n := by
  have hz := norm_auxiliaryColumn_lt_one a q hlocal n
  have hbinomial := qBinomialTheorem_crossMultiplied 0 q
    ((a * q) * (q ^ 2) ^ n) hlocal.1 hz
  have hzero :
      qPochhammerInfinity (0 * ((a * q) * (q ^ 2) ^ n)) q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzero] at hbinomial
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) q hlocal.1 (2 * n)
  have hparameter : (a * q) * q ^ (2 * n) =
      (a * q) * (q ^ 2) ^ n := by
    rw [← pow_mul]
  rw [hparameter] at hsplit
  rw [auxiliaryColumn_eq, hsplit]
  unfold leftTerm Entry_1_4_6.eulerParameterTerm
  calc
    RNotes.Upstream.finiteQPoch (a * q) q (2 * n) *
          qPochhammerInfinity ((a * q) * (q ^ 2) ^ n) q *
          (((-1 : ℂ) ^ n * (q ^ 2) ^ RNotesQseries.triangular n /
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) *
            qBinomialSeries 0 q ((a * q) * (q ^ 2) ^ n)) =
        RNotes.Upstream.finiteQPoch (a * q) q (2 * n) *
          ((-1 : ℂ) ^ n * (q ^ 2) ^ RNotesQseries.triangular n /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) *
          (qPochhammerInfinity ((a * q) * (q ^ 2) ^ n) q *
            qBinomialSeries 0 q ((a * q) * (q ^ 2) ^ n)) := by ring
    _ = RNotes.Upstream.finiteQPoch (a * q) q (2 * n) *
          ((-1 : ℂ) ^ n * (q ^ 2) ^ RNotesQseries.triangular n /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) := by
      rw [hbinomial, mul_one]
    _ = (-1 : ℂ) ^ n *
          RNotes.Upstream.finiteQPoch (a * q) q (2 * n) *
          q ^ (n * (n + 1)) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [← pow_mul, RNotesQseries.two_mul_triangular]
      ring

/-! ### Assembly of equation (1.4.23) -/

/-- Summing the common double series in opposite orders gives (1.4.23)
with `(a*q;q)∞` kept as a single product. -/
theorem auxiliaryIdentity_raw (a q : ℂ) (hlocal : localDomain a q) :
    qPochhammerInfinity q q * qPochhammerInfinity (a * q) q *
        auxiliarySeries a q =
      qPochhammerInfinity q (q ^ 2) * leftSeries a q := by
  have hdouble := auxiliaryDoubleTerm_summable a q hlocal
  rw [auxiliarySeries, leftSeries]
  calc
    qPochhammerInfinity q q * qPochhammerInfinity (a * q) q *
          (∑' m : ℕ, auxiliaryTerm a q m) =
        qPochhammerInfinity (a * q) q *
          (∑' m : ℕ,
            qPochhammerInfinity q q * auxiliaryTerm a q m) := by
      rw [tsum_mul_left]
      ring
    _ = qPochhammerInfinity (a * q) q *
          (∑' m : ℕ,
            qPochhammerInfinity q (q ^ 2) *
              (∑' n : ℕ, auxiliaryDoubleTerm a q m n)) := by
      rw [tsum_congr fun m => (oddProduct_mul_auxiliaryRow a q m hlocal.1).symm]
    _ = qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (a * q) q *
          (∑' m : ℕ, ∑' n : ℕ, auxiliaryDoubleTerm a q m n) := by
      rw [tsum_mul_left]
      ring
    _ = qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (a * q) q *
          (∑' n : ℕ, ∑' m : ℕ, auxiliaryDoubleTerm a q m n) := by
      rw [hdouble.tsum_comm]
    _ = qPochhammerInfinity q (q ^ 2) *
          (∑' n : ℕ,
            qPochhammerInfinity (a * q) q *
              (∑' m : ℕ, auxiliaryDoubleTerm a q m n)) := by
      rw [tsum_mul_left]
      ring
    _ = qPochhammerInfinity q (q ^ 2) *
          (∑' n : ℕ, leftTerm a q n) := by
      rw [tsum_congr fun n => aProduct_mul_auxiliaryColumn a q n hlocal]

/-- Equation (1.4.23) in the exact product normalization of the source. -/
theorem auxiliaryIdentity (a q : ℂ) (hlocal : localDomain a q) :
    auxiliaryStatement a q := by
  have hraw := auxiliaryIdentity_raw a q hlocal
  have haSplit := product_a_even_odd a q hlocal.1
  rw [auxiliaryStatement]
  calc
    qPochhammerInfinity q q *
          qPochhammerInfinity (a * q) (q ^ 2) *
          qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          auxiliarySeries a q =
        qPochhammerInfinity q q *
          (qPochhammerInfinity (a * q) (q ^ 2) *
            qPochhammerInfinity (a * q ^ 2) (q ^ 2)) *
          auxiliarySeries a q := by ring
    _ = qPochhammerInfinity q q * qPochhammerInfinity (a * q) q *
          auxiliarySeries a q := by rw [← haSplit]
    _ = qPochhammerInfinity q (q ^ 2) * leftSeries a q := hraw

/-! ## Specialization of Entry 1.4.13 -/

/-- The denominator `(q;q)_n` is regular after setting `b=1`. -/
theorem specializedDenominatorAdmissible (q : ℂ)
    (hq : chapterDomain q) :
    Entry_1_4_13.DenominatorAdmissible 1 q := by
  intro n
  simpa using finiteEulerPochhammer_ne_zero q hq n

/-- The specialized source-left series is the auxiliary series. -/
theorem specializedLeftSeries_eq (a q : ℂ) :
    Entry_1_4_13.leftSeries a 1 q = auxiliarySeries a q := by
  rw [Entry_1_4_13.leftSeries, auxiliarySeries]
  apply tsum_congr
  intro n
  unfold Entry_1_4_13.leftTerm auxiliaryTerm
  simp

/-- The specialized even branch is the first right series. -/
theorem specializedFirstRightSeries_eq (a q : ℂ) :
    Entry_1_4_13.firstRightSeries a 1 q = firstRightSeries a q := by
  rw [Entry_1_4_13.firstRightSeries, firstRightSeries]
  apply tsum_congr
  intro n
  unfold Entry_1_4_13.firstRightTerm firstRightTerm
  simp

/-- The specialized odd branch is the second right series. -/
theorem specializedSecondRightSeries_eq (a q : ℂ) :
    Entry_1_4_13.secondRightSeries a 1 q = secondRightSeries a q := by
  rw [Entry_1_4_13.secondRightSeries, secondRightSeries]
  apply tsum_congr
  intro n
  unfold Entry_1_4_13.secondRightTerm secondRightTerm
  simp

/-- Entry 1.4.13 after setting `b=1`, in the product-multiplied form used
by the proof of Entry 1.4.16. -/
theorem specializedParityIdentity (a q : ℂ) (hlocal : localDomain a q) :
    qPochhammerInfinity (a * q) (q ^ 2) *
        qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
        qPochhammerInfinity q q * auxiliarySeries a q =
      qPochhammerInfinity (a * q ^ 2) (q ^ 2) * firstRightSeries a q -
        qPochhammerInfinity (a * q) (q ^ 2) * secondRightSeries a q := by
  have hsource : Entry_1_4_13.sourceDomain a q := hlocal
  have hden := specializedDenominatorAdmissible q hlocal.1
  have hbridge := Entry_1_4_13.relationToSource a 1 q hsource hden
  have hcross := Entry_1_4_13.crossMultiplied a 1 q hsource
  rw [Entry_1_4_13.crossMultipliedStatement] at hcross
  rw [specializedLeftSeries_eq a q] at hbridge
  have hbridge' :
      qPochhammerInfinity q q * auxiliarySeries a q =
        Entry_1_4_13.extendedLeftSeries a 1 q := by
    simpa using hbridge
  rw [specializedFirstRightSeries_eq a q,
    specializedSecondRightSeries_eq a q] at hcross
  rw [← hbridge'] at hcross
  simpa [mul_assoc, mul_comm, mul_left_comm] using hcross

/-! ## Local source identity -/

/-- On `‖a‖<1`, specialized Entry 1.4.13 and equation (1.4.23) prove the
printed formula. -/
theorem localIdentity (a q : ℂ) (hlocal : localDomain a q) :
    statement a q := by
  have haux := auxiliaryIdentity a q hlocal
  have hparity := specializedParityIdentity a q hlocal
  rw [auxiliaryStatement] at haux
  rw [statement]
  have hparity' :
      qPochhammerInfinity q q *
          qPochhammerInfinity (a * q) (q ^ 2) *
          qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          auxiliarySeries a q =
        qPochhammerInfinity (a * q ^ 2) (q ^ 2) * firstRightSeries a q -
          qPochhammerInfinity (a * q) (q ^ 2) * secondRightSeries a q := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hparity
  exact haux.symm.trans hparity'

/-! ## Entire dependence on the parameter -/

/-!
The left series contains `(a*q;q)_(2n)`, whereas the reusable engine from
Entry 1.4.14 uses a product of length `n`.  The following small extension
records the same normal-convergence argument for the even truncation length.
Its hypotheses are deliberately expressed in terms of the fixed weights, so
later entries with `(z*c;Q)_(2n)` can reuse it unchanged.
-/

/-- A linearly parameterized finite q-Pochhammer series whose `n`th product
has length `2n`. -/
noncomputable def evenLinearPochSeriesTerm
    (c Q : ℂ) (weight : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (z * c) Q (2 * n) * weight n

/-- The sum of the even-length finite-q-Pochhammer terms. -/
noncomputable def evenLinearPochSeries
    (c Q : ℂ) (weight : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, evenLinearPochSeriesTerm c Q weight z n

/-- The termwise derivative of the even-length series. -/
noncomputable def evenLinearPochSeriesDerivTerm
    (c Q : ℂ) (weight : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  EntirePochSeries.parameterDeriv c Q (2 * n) z * weight n

/-- Each even-length summand has the expected recursive derivative. -/
theorem hasDerivAt_evenLinearPochSeriesTerm
    (c Q : ℂ) (weight : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    HasDerivAt (fun w : ℂ => evenLinearPochSeriesTerm c Q weight w n)
      (evenLinearPochSeriesDerivTerm c Q weight z n) z := by
  unfold evenLinearPochSeriesTerm evenLinearPochSeriesDerivTerm
  exact
    (EntirePochSeries.hasDerivAt_finiteQPoch_parameter c Q z (2 * n)).mul_const
      (weight n)

/-- Quadratic decay in the fixed weights makes the even-length series
entire.  The compact-disk product bound contributes `K^(2n)`, hence the
appearance of `K²` when applying the supplied summability hypotheses. -/
theorem differentiable_evenLinearPochSeries
    (c Q : ℂ) (weight : ℕ → ℂ) (hQ : ‖Q‖ < 1)
    (hsum : ∀ K : ℝ, 0 ≤ K →
      Summable (fun n : ℕ => K ^ n * ‖weight n‖))
    (hderiv : ∀ K : ℝ, 0 ≤ K →
      Summable (fun n : ℕ => (n : ℝ) * K ^ n * ‖weight n‖)) :
    Differentiable ℂ (evenLinearPochSeries c Q weight) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  let K : ℝ := 1 + R * ‖c‖
  have hR0 : 0 ≤ R := by
    dsimp [R]
    positivity
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hzR : ‖z‖ ≤ R := by
    dsimp [R]
    linarith
  have hzball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have htermMajor := hsum (K ^ 2) (sq_nonneg K)
  have hderivMajor :=
    (hderiv (K ^ 2) (sq_nonneg K)).mul_left (2 * ‖c‖)
  have hsumz : Summable (fun n : ℕ =>
      evenLinearPochSeriesTerm c Q weight z n) := by
    apply htermMajor.of_norm_bounded
    intro n
    rw [evenLinearPochSeriesTerm, norm_mul]
    calc
      ‖RNotes.Upstream.finiteQPoch (z * c) Q (2 * n)‖ * ‖weight n‖ ≤
          K ^ (2 * n) * ‖weight n‖ := by
        gcongr
        exact EntirePochSeries.norm_finiteQPoch_parameter_le
          c Q z R hQ hR0 hzR (2 * n)
      _ = (K ^ 2) ^ n * ‖weight n‖ := by rw [pow_mul]
  have hbound :
      ∀ n : ℕ, ∀ y : ℂ, y ∈ Metric.ball (0 : ℂ) R →
        ‖evenLinearPochSeriesDerivTerm c Q weight y n‖ ≤
          (2 * ‖c‖) * ((n : ℝ) * (K ^ 2) ^ n * ‖weight n‖) := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := by
      have hymem := Metric.mem_ball.mp hy
      simpa [dist_zero_left] using hymem.le
    have hd := EntirePochSeries.norm_parameterDeriv_le
      c Q y R hQ hR0 hyR (2 * n)
    rw [evenLinearPochSeriesDerivTerm, norm_mul]
    calc
      ‖EntirePochSeries.parameterDeriv c Q (2 * n) y‖ * ‖weight n‖ ≤
          (((2 * n : ℕ) : ℝ) * ‖c‖ * K ^ (2 * n)) * ‖weight n‖ :=
        mul_le_mul_of_nonneg_right hd (norm_nonneg (weight n))
      _ = (2 * ‖c‖) *
          ((n : ℝ) * (K ^ 2) ^ n * ‖weight n‖) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, pow_mul]
        ring
  change DifferentiableAt ℂ
    (fun z : ℂ => ∑' n : ℕ,
      evenLinearPochSeriesTerm c Q weight z n) z
  exact
    (hasDerivAt_tsum_of_isPreconnected hderivMajor Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun n y _hy => hasDerivAt_evenLinearPochSeriesTerm c Q weight y n)
      hbound hzball hsumz hzball).differentiableAt

/-! ### Normal convergence of the three source series -/

/-- The fixed coefficient of `(a*q;q)_(2n)` on the left. -/
noncomputable def leftWeight (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n * (n + 1)) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The fixed coefficient in the even right branch. -/
noncomputable def firstRightWeight (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n ^ 2 + n) /
    RNotes.Upstream.finiteQPoch q q (2 * n)

/-- The fixed coefficient in the odd right branch. -/
noncomputable def secondRightWeight (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n ^ 2 + 3 * n + 1) /
    RNotes.Upstream.finiteQPoch q q (2 * n + 1)

/-- The exponent `n(n+1)` gives at least triangular decay. -/
theorem norm_leftPower_le_triangular (q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    ‖q ^ (n * (n + 1))‖ ≤
      ‖q ^ RNotesQseries.triangular n‖ := by
  rw [norm_pow, norm_pow]
  apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
  have ht := RNotesQseries.two_mul_triangular n
  omega

/-- The first right exponent dominates a triangular exponent. -/
theorem norm_firstRightPower_le_triangular (q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    ‖q ^ (2 * n ^ 2 + n)‖ ≤
      ‖q ^ RNotesQseries.triangular n‖ := by
  rw [norm_pow, norm_pow]
  apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
  have ht := RNotesQseries.two_mul_triangular n
  nlinarith

/-- The second right exponent also dominates a triangular exponent. -/
theorem norm_secondRightPower_le_triangular (q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    ‖q ^ (2 * n ^ 2 + 3 * n + 1)‖ ≤
      ‖q ^ RNotesQseries.triangular n‖ := by
  rw [norm_pow, norm_pow]
  apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
  have ht := RNotesQseries.two_mul_triangular n
  nlinarith

/-- The left source series is entire in `a`. -/
theorem differentiable_leftSeries (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (fun a : ℂ => leftSeries a q) := by
  have hq2 := norm_q_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  have hweight : ∀ n, ‖leftWeight q n‖ ≤
      C * ‖q ^ RNotesQseries.triangular n‖ := by
    intro n
    rw [leftWeight, div_eq_mul_inv, norm_mul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
    calc
      ‖q ^ (n * (n + 1))‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
        ‖q ^ RNotesQseries.triangular n‖ * C := by
          gcongr
          · exact norm_leftPower_le_triangular q hq n
          · exact hC n
      _ = C * ‖q ^ RNotesQseries.triangular n‖ := by ring
  have hd := differentiable_evenLinearPochSeries q q (leftWeight q) hq
    (fun K hK => Entry_1_4_14.summable_pow_mul_of_norm_le_triangular
      (leftWeight q) q C K hq hK hweight)
    (fun K hK =>
      Entry_1_4_14.summable_natCast_mul_pow_of_norm_le_triangular
        (leftWeight q) q C K hq hK hweight)
  have hseries :
      (fun a : ℂ => leftSeries a q) =
        evenLinearPochSeries q q (leftWeight q) := by
    funext a
    apply tsum_congr
    intro n
    unfold leftTerm leftWeight evenLinearPochSeriesTerm
    ring
  rw [hseries]
  exact hd

/-- The even right source series is entire in `a`. -/
theorem differentiable_firstRightSeries (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (fun a : ℂ => firstRightSeries a q) := by
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
      (eulerPochhammerInfinity_ne_zero q hq)
  have hweight : ∀ n, ‖firstRightWeight q n‖ ≤
      C * ‖q ^ RNotesQseries.triangular n‖ := by
    intro n
    rw [firstRightWeight, div_eq_mul_inv, norm_mul]
    calc
      ‖q ^ (2 * n ^ 2 + n)‖ *
          ‖(RNotes.Upstream.finiteQPoch q q (2 * n))⁻¹‖ ≤
        ‖q ^ RNotesQseries.triangular n‖ * C := by
          gcongr
          · exact norm_firstRightPower_le_triangular q hq n
          · exact hC (2 * n)
      _ = C * ‖q ^ RNotesQseries.triangular n‖ := by ring
  have hd := EntirePochSeries.differentiable_linearPochSeries
    q (q ^ 2) (firstRightWeight q) (norm_q_sq_lt_one q hq)
    (fun K hK => Entry_1_4_14.summable_pow_mul_of_norm_le_triangular
      (firstRightWeight q) q C K hq hK hweight)
    (fun K hK =>
      Entry_1_4_14.summable_natCast_mul_pow_of_norm_le_triangular
        (firstRightWeight q) q C K hq hK hweight)
  have hseries :
      (fun a : ℂ => firstRightSeries a q) =
        EntirePochSeries.linearPochSeries
          q (q ^ 2) (firstRightWeight q) := by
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
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
      (eulerPochhammerInfinity_ne_zero q hq)
  have hweight : ∀ n, ‖secondRightWeight q n‖ ≤
      C * ‖q ^ RNotesQseries.triangular n‖ := by
    intro n
    rw [secondRightWeight, div_eq_mul_inv, norm_mul]
    calc
      ‖q ^ (2 * n ^ 2 + 3 * n + 1)‖ *
          ‖(RNotes.Upstream.finiteQPoch q q (2 * n + 1))⁻¹‖ ≤
        ‖q ^ RNotesQseries.triangular n‖ * C := by
          gcongr
          · exact norm_secondRightPower_le_triangular q hq n
          · exact hC (2 * n + 1)
      _ = C * ‖q ^ RNotesQseries.triangular n‖ := by ring
  have hd := EntirePochSeries.differentiable_linearPochSeries
    (q ^ 2) (q ^ 2) (secondRightWeight q) (norm_q_sq_lt_one q hq)
    (fun K hK => Entry_1_4_14.summable_pow_mul_of_norm_le_triangular
      (secondRightWeight q) q C K hq hK hweight)
    (fun K hK =>
      Entry_1_4_14.summable_natCast_mul_pow_of_norm_le_triangular
        (secondRightWeight q) q C K hq hK hweight)
  have hseries :
      (fun a : ℂ => secondRightSeries a q) =
        EntirePochSeries.linearPochSeries
          (q ^ 2) (q ^ 2) (secondRightWeight q) := by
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
  qPochhammerInfinity q (q ^ 2) * leftSeries a q

/-- Euler parameter series replace the two varying products on the right. -/
noncomputable def rightEntireFunction (q a : ℂ) : ℂ :=
  Entry_1_4_6.eulerParameterSeries (q ^ 2) (-a) *
      firstRightSeries a q -
    Entry_1_4_6.eulerParameterSeries (q ^ 2) (-a / q) *
      secondRightSeries a q

/-- Euler's series represents `(a*q²;q²)∞`. -/
theorem firstProductSeries_eq (q a : ℂ) (hq : chapterDomain q) :
    Entry_1_4_6.eulerParameterSeries (q ^ 2) (-a) =
      qPochhammerInfinity (a * q ^ 2) (q ^ 2) := by
  have h := Entry_1_4_6.eulerParameterSeries_eq_product
    (q ^ 2) (-a) (norm_q_sq_lt_one q hq)
  convert h using 1 <;> (try rfl)
  ring_nf

/-- Euler's series with parameter `-a/q` represents `(a*q;q²)∞`.
Lean's totalized division also makes the formula correct at `q=0`, where
both product parameters vanish. -/
theorem secondProductSeries_eq (q a : ℂ) (hq : chapterDomain q) :
    Entry_1_4_6.eulerParameterSeries (q ^ 2) (-a / q) =
      qPochhammerInfinity (a * q) (q ^ 2) := by
  have h := Entry_1_4_6.eulerParameterSeries_eq_product
    (q ^ 2) (-a / q) (norm_q_sq_lt_one q hq)
  convert h using 1 <;> (try rfl)
  field_simp

/-- The continued left side is entire in `a`. -/
theorem differentiable_leftEntireFunction (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (leftEntireFunction q) := by
  first | exact (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity q (q ^ 2))
        | (have hsimpa_aux := (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity q (q ^ 2)); simp only [leftEntireFunction, Differentiable] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity q (q ^ 2)); simp only [leftEntireFunction, Differentiable] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta leftEntireFunction; simpa only [leftEntireFunction, Differentiable] using (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity q (q ^ 2)))
        | (delta Differentiable; simpa only [leftEntireFunction, Differentiable] using (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity q (q ^ 2)))
        | simpa only [leftEntireFunction, Differentiable] using (differentiable_leftSeries q hq).const_mul (qPochhammerInfinity q (q ^ 2))

/-- The continued right side is entire in `a`. -/
theorem differentiable_rightEntireFunction (q : ℂ) (hq : chapterDomain q) :
    Differentiable ℂ (rightEntireFunction q) := by
  have hEuler := Entry_1_4_6.differentiable_eulerParameterSeries
    (q ^ 2) (norm_q_sq_lt_one q hq)
  have hfirstProduct : Differentiable ℂ
      (fun a : ℂ => Entry_1_4_6.eulerParameterSeries (q ^ 2) (-a)) := by
    first | exact hEuler.comp differentiable_id.neg
          | (have hsimpa_aux := hEuler.comp differentiable_id.neg; simp only [Function.comp_apply, Differentiable] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hEuler.comp differentiable_id.neg; simp only [Function.comp_apply, Differentiable] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta Function.comp_apply; simpa only [Function.comp_apply, Differentiable] using hEuler.comp differentiable_id.neg)
          | (delta Differentiable; simpa only [Function.comp_apply, Differentiable] using hEuler.comp differentiable_id.neg)
          | simpa only [Function.comp_apply, Differentiable] using hEuler.comp differentiable_id.neg
  have hsecondProduct : Differentiable ℂ
      (fun a : ℂ =>
        Entry_1_4_6.eulerParameterSeries (q ^ 2) (-a / q)) := by
    first | exact hEuler.comp (differentiable_id.neg.div_const q)
          | (have hsimpa_aux := hEuler.comp (differentiable_id.neg.div_const q); simp only [Function.comp_apply, Differentiable] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hEuler.comp (differentiable_id.neg.div_const q); simp only [Function.comp_apply, Differentiable] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta Function.comp_apply; simpa only [Function.comp_apply, Differentiable] using hEuler.comp (differentiable_id.neg.div_const q))
          | (delta Differentiable; simpa only [Function.comp_apply, Differentiable] using hEuler.comp (differentiable_id.neg.div_const q))
          | simpa only [Function.comp_apply, Differentiable] using hEuler.comp (differentiable_id.neg.div_const q)
  exact (hfirstProduct.mul (differentiable_firstRightSeries q hq)).sub
    (hsecondProduct.mul (differentiable_secondRightSeries q hq))

/-- The local source proof gives equality of the entire functions throughout
a punctured neighborhood of zero. -/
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
    firstProductSeries_eq q a hq,
    secondProductSeries_eq q a hq]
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
    firstProductSeries_eq q a hq,
    secondProductSeries_eq q a hq] at ha
  rw [statement]
  exact ha

/-- Entry 1.4.16 on the full printed domain. -/
theorem identity (a q : ℂ) (hq : chapterDomain q) :
    statement a q :=
  entireIdentity a q hq

end RNotes.PartII.Chapter01.Entry_1_4_16


