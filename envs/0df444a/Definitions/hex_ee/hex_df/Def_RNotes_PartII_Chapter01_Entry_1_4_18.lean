-- Prove2me | Definitions.hex_ee.hex_df.Def_RNotes_PartII_Chapter01_Entry_1_4_18
-- name    : RNotes_PartII_Chapter01_Entry_1_4_18
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:53:13.868253+00:00
-- url     : https://prove2.me/theorems/eedf20e3-5269-5f4f-9c1c-75a5fc7a15db
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_18
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_18` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 31 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_18 of the rnote repository at 163a232e.

import Definitions.hex_a0.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_4_17

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.18 (corrected in the source)

Andrews--Berndt, Part II, Entry 1.4.18, printed page 22 (one-based chapter
PDF page 18), repairs a crossed-out and incomplete notebook formula.  With
`t=-a/b`, its simplified mathematical content is

    ∑ n≥0 (t;q²)_n b^n q^(n(n+1)/2)
      / ((q;q)_n (a*q²;q²)_n)
      = (-b*q;q)∞ (t;q²)∞ / (a*q²;q²)∞
          * ∑ n≥0 (-b*q²;q²)_n t^n
              / ((q²;q²)_n (-b*q;q)_(2n)).

The book assumes only `b≠0`, in addition to the chapter convention
`‖q‖<1`.  This is still insufficient: finite denominators may vanish, and
the final series generically has radius one in `t`.  We state the analytic
identity on the natural local domain `‖t‖<1`, prove a denominator-free form,
and recover the source's unsimplified quotient formula on an explicit regular
locus.

The proof exposes the limit of Heine's transformation used by the book.  One
absolutely summable double series has q-binomial rows and Euler columns.
Finite-prefix cancellation converts its two summation orders into the two
sides of the corrected identity.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_18

open RNotes

/-! ## Source and corrected formulations -/

/-- The hypotheses printed with the corrected entry. -/
def printedDomain (b q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ b ≠ 0

/-- The additional convergence condition required by the transformed
series. -/
def localDomain (a b q : ℂ) : Prop :=
  printedDomain b q ∧ ‖-a / b‖ < 1

/-- Regularity of the finite `(a*q²;q²)_n` denominators. -/
def LeftDenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n ≠ 0

/-- Regularity of the finite `(-b*q;q)_(2n)` denominators. -/
def RightDenominatorAdmissible (b q : ℂ) : Prop :=
  ∀ n : ℕ,
    RNotes.Upstream.finiteQPoch (-b * q) q (2 * n) ≠ 0

/-- Regularity of the extra `(a*q;q)∞` denominator retained by the
source's unsimplified presentation. -/
def MiddleDenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch (a * q) q n ≠ 0

/-- The `n`th term on the left of Entry 1.4.18. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-a / b) (q ^ 2) n *
      b ^ n * q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n)

/-- The left source series. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- The `n`th term in the transformed series. -/
noncomputable def rightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n *
      (-a / b) ^ n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (-b * q) q (2 * n))

/-- The transformed source series. -/
noncomputable def rightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b q n

/-- Entry 1.4.18 in the source's unsimplified quotient presentation. -/
noncomputable def literalStatement (a b q : ℂ) : Prop :=
  leftSeries a b q =
    qPochhammerInfinity (-b * q) q /
        qPochhammerInfinity (a * q) q *
      (qPochhammerInfinity (-a / b) (q ^ 2) *
          qPochhammerInfinity (a * q) q /
          qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
        rightSeries a b q)

/-- Cancelling `(a*q²;q²)_n` against its outside product gives this
left continuation term. -/
noncomputable def extendedLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (a * q ^ 2 * (q ^ 2) ^ n) (q ^ 2) *
    RNotes.Upstream.finiteQPoch (-a / b) (q ^ 2) n *
      b ^ n * q ^ RNotesQseries.triangular n /
        RNotes.Upstream.finiteQPoch q q n

/-- The denominator-free continuation of
`(a*q²;q²)∞ * leftSeries`. -/
noncomputable def extendedLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, extendedLeftTerm a b q n

/-- Cancelling `(-b*q;q)_(2n)` against its outside product gives this
right continuation term. -/
noncomputable def extendedRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-b * q * q ^ (2 * n)) q *
    RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n *
      (-a / b) ^ n /
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The denominator-free continuation of
`(-b*q;q)∞ * rightSeries`. -/
noncomputable def extendedRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, extendedRightTerm a b q n

/-- The denominator-free analytic core of Entry 1.4.18. -/
noncomputable def correctedStatement (a b q : ℂ) : Prop :=
  extendedLeftSeries a b q =
    qPochhammerInfinity (-a / b) (q ^ 2) *
      extendedRightSeries a b q

/-! ## Source-domain failure -/

/-- The printed domain permits a zero left finite denominator.  With
`q=1/2`, `a=4`, and `b=1`, `(a*q²;q²)_1=(1;q²)_1=0`. -/
theorem printedDomain_not_leftDenominatorAdmissible :
    ∃ a b q : ℂ,
      printedDomain b q ∧ ¬ LeftDenominatorAdmissible a q := by
  refine ⟨4, 1, (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [printedDomain, Complex.norm_real]
  · intro hden
    have hbad := hden 1
    norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## The limiting Heine double series -/

/-- The double-series kernel after the source's internal Heine parameter
tends to zero. -/
noncomputable def doubleTerm (a b q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
    Entry_1_4_6.eulerParameterTerm q b m * (q ^ 2) ^ (n * m)

/-- A row is Euler's product series with parameter `b*(q²)^n`. -/
theorem doubleTerm_eq_rowTerm (a b q : ℂ) (n m : ℕ) :
    doubleTerm a b q n m =
      qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
        Entry_1_4_6.eulerParameterTerm q (b * (q ^ 2) ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- A column is the q-binomial series at the shifted argument
`(-a/b)*(q²)^m`. -/
theorem doubleTerm_eq_columnTerm (a b q : ℂ) (n m : ℕ) :
    doubleTerm a b q n m =
      Entry_1_4_6.eulerParameterTerm q b m *
        qBinomialTerm (-b * q ^ 2) (q ^ 2)
          ((-a / b) * (q ^ 2) ^ m) n := by
  unfold doubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- The mixed q-power can only decrease the norm of a product of the two
one-variable coefficients.  Isolating this estimate keeps elaboration of the
subsequent product-series argument small. -/
theorem norm_doubleTerm_le (a b q : ℂ) (n m : ℕ) (hq : ‖q‖ < 1) :
    ‖doubleTerm a b q n m‖ ≤
      ‖qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n‖ *
        ‖Entry_1_4_6.eulerParameterTerm q b m‖ := by
  let x := qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n
  let y := Entry_1_4_6.eulerParameterTerm q b m
  let z := (q ^ 2) ^ (n * m)
  have hz : ‖z‖ ≤ 1 := by
    dsimp [z]
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg (q ^ 2))
      (Entry_1_4_14.norm_q_sq_lt_one q hq).le
  change ‖x * y * z‖ ≤ ‖x‖ * ‖y‖
  calc
    ‖x * y * z‖ = (‖x‖ * ‖y‖) * ‖z‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ (‖x‖ * ‖y‖) * 1 :=
      mul_le_mul_of_nonneg_left hz
        (mul_nonneg (norm_nonneg x) (norm_nonneg y))
    _ = ‖x‖ * ‖y‖ := by ring

/-- The limiting double series is absolutely summable on `‖-a/b‖<1`. -/
theorem doubleTerm_summable (a b q : ℂ) (hlocal : localDomain a b q) :
    Summable (Function.uncurry (doubleTerm a b q)) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hlocal.1.1
  have hbin := qBinomialSeries_summable
    (-b * q ^ 2) (q ^ 2) (-a / b) hq2 hlocal.2
  have heuler := Entry_1_4_8.eulerParameterSeries_summable q b hlocal.1.1
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm q b p.2‖) :=
    hbin.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  simpa only [Function.uncurry_apply_pair] using
    norm_doubleTerm_le a b q n m hlocal.1.1

/-! ### Row and column evaluations -/

/-- Euler evaluates a row as the shifted `(-b*q;q)∞` tail. -/
theorem row_eq (a b q : ℂ) (n : ℕ) (hq : ‖q‖ < 1) :
    (∑' m : ℕ, doubleTerm a b q n m) =
      qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
        qPochhammerInfinity (-b * q * q ^ (2 * n)) q := by
  calc
    (∑' m : ℕ, doubleTerm a b q n m) =
        ∑' m : ℕ,
          qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
            Entry_1_4_6.eulerParameterTerm q (b * (q ^ 2) ^ n) m :=
      tsum_congr (doubleTerm_eq_rowTerm a b q n)
    _ = qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
          Entry_1_4_6.eulerParameterSeries q (b * (q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
          qPochhammerInfinity (-(b * (q ^ 2) ^ n) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q (b * (q ^ 2) ^ n) hq]
    _ = qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
          qPochhammerInfinity (-b * q * q ^ (2 * n)) q := by
      congr 2
      rw [← pow_mul]
      ring

/-- A row is exactly one term of the extended transformed series. -/
theorem extendedRightTerm_eq_row (a b q : ℂ) (n : ℕ)
    (hq : ‖q‖ < 1) :
    extendedRightTerm a b q n = ∑' m : ℕ, doubleTerm a b q n m := by
  rw [row_eq a b q n hq]
  unfold extendedRightTerm qBinomialTerm qBinomialCoefficient
  ring

/-- Every shifted q-binomial argument remains in its convergence disk. -/
theorem norm_columnArgument_lt_one (a b q : ℂ)
    (hlocal : localDomain a b q) (m : ℕ) :
    ‖(-a / b) * (q ^ 2) ^ m‖ < 1 := by
  rw [norm_mul]
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hlocal.1.1
  have hpow : ‖(q ^ 2) ^ m‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  exact mul_lt_one_of_nonneg_of_lt_one_left
    (norm_nonneg (-a / b)) hlocal.2 hpow

/-- A column is the shifted q-binomial series. -/
theorem column_eq (a b q : ℂ) (m : ℕ) :
    (∑' n : ℕ, doubleTerm a b q n m) =
      Entry_1_4_6.eulerParameterTerm q b m *
        qBinomialSeries (-b * q ^ 2) (q ^ 2)
          ((-a / b) * (q ^ 2) ^ m) := by
  calc
    (∑' n : ℕ, doubleTerm a b q n m) =
        ∑' n : ℕ,
          Entry_1_4_6.eulerParameterTerm q b m *
            qBinomialTerm (-b * q ^ 2) (q ^ 2)
              ((-a / b) * (q ^ 2) ^ m) n :=
      tsum_congr fun n => doubleTerm_eq_columnTerm a b q n m
    _ = Entry_1_4_6.eulerParameterTerm q b m *
          qBinomialSeries (-b * q ^ 2) (q ^ 2)
            ((-a / b) * (q ^ 2) ^ m) := by
      rw [qBinomialSeries, tsum_mul_left]

/-- Multiplication by `(-a/b;q²)∞` evaluates a column as one extended
left summand. -/
theorem ratioProduct_mul_column (a b q : ℂ) (m : ℕ)
    (hlocal : localDomain a b q) :
    qPochhammerInfinity (-a / b) (q ^ 2) *
        (∑' n : ℕ, doubleTerm a b q n m) =
      extendedLeftTerm a b q m := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hlocal.1.1
  have hz := norm_columnArgument_lt_one a b q hlocal m
  have hbinomial := qBinomialTheorem_crossMultiplied
    (-b * q ^ 2) (q ^ 2) ((-a / b) * (q ^ 2) ^ m) hq2 hz
  have hratioSplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a / b) (q ^ 2) hq2 m
  have hproduct :
      (-b * q ^ 2) * ((-a / b) * (q ^ 2) ^ m) =
        a * q ^ 2 * (q ^ 2) ^ m := by
    field_simp [hlocal.1.2]
  rw [hproduct] at hbinomial
  rw [column_eq, hratioSplit]
  unfold extendedLeftTerm Entry_1_4_6.eulerParameterTerm
  calc
    RNotes.Upstream.finiteQPoch (-a / b) (q ^ 2) m *
          qPochhammerInfinity ((-a / b) * (q ^ 2) ^ m) (q ^ 2) *
          ((b ^ m * q ^ RNotesQseries.triangular m /
              RNotes.Upstream.finiteQPoch q q m) *
            qBinomialSeries (-b * q ^ 2) (q ^ 2)
              ((-a / b) * (q ^ 2) ^ m)) =
        RNotes.Upstream.finiteQPoch (-a / b) (q ^ 2) m *
          (b ^ m * q ^ RNotesQseries.triangular m /
            RNotes.Upstream.finiteQPoch q q m) *
          (qPochhammerInfinity ((-a / b) * (q ^ 2) ^ m) (q ^ 2) *
            qBinomialSeries (-b * q ^ 2) (q ^ 2)
              ((-a / b) * (q ^ 2) ^ m)) := by ring
    _ = RNotes.Upstream.finiteQPoch (-a / b) (q ^ 2) m *
          (b ^ m * q ^ RNotesQseries.triangular m /
            RNotes.Upstream.finiteQPoch q q m) *
          qPochhammerInfinity (a * q ^ 2 * (q ^ 2) ^ m) (q ^ 2) := by
      rw [hbinomial]
    _ = qPochhammerInfinity (a * q ^ 2 * (q ^ 2) ^ m) (q ^ 2) *
          RNotes.Upstream.finiteQPoch (-a / b) (q ^ 2) m *
          b ^ m * q ^ RNotesQseries.triangular m /
            RNotes.Upstream.finiteQPoch q q m := by ring

/-! ### Assembly of the corrected identity -/

/-- The two summation orders of the limiting Heine double series prove the
denominator-free corrected statement. -/
theorem correctedIdentity (a b q : ℂ) (hlocal : localDomain a b q) :
    correctedStatement a b q := by
  have hdouble := doubleTerm_summable a b q hlocal
  rw [correctedStatement, extendedLeftSeries, extendedRightSeries]
  calc
    (∑' m : ℕ, extendedLeftTerm a b q m) =
        ∑' m : ℕ,
          qPochhammerInfinity (-a / b) (q ^ 2) *
            (∑' n : ℕ, doubleTerm a b q n m) := by
      exact tsum_congr fun m => (ratioProduct_mul_column a b q m hlocal).symm
    _ = qPochhammerInfinity (-a / b) (q ^ 2) *
          (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b q n m) := by
      rw [tsum_mul_left]
    _ = qPochhammerInfinity (-a / b) (q ^ 2) *
          (∑' n : ℕ, ∑' m : ℕ, doubleTerm a b q n m) := by
      rw [hdouble.tsum_comm]
    _ = qPochhammerInfinity (-a / b) (q ^ 2) *
          (∑' n : ℕ, extendedRightTerm a b q n) := by
      rw [tsum_congr fun n => (extendedRightTerm_eq_row
        a b q n hlocal.1.1).symm]

/-! ## Bridges back to the printed quotients -/

/-- The left outside product cancels every regular finite denominator. -/
theorem leftProduct_mul_leftSeries (a b q : ℂ)
    (hlocal : localDomain a b q)
    (hden : LeftDenominatorAdmissible a q) :
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) * leftSeries a b q =
      extendedLeftSeries a b q := by
  rw [leftSeries, extendedLeftSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hlocal.1.1
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a * q ^ 2) (q ^ 2) hq2 n
  rw [hsplit]
  unfold leftTerm extendedLeftTerm
  field_simp [hden n, finiteEulerPochhammer_ne_zero q hlocal.1.1 n]

/-- The right outside product cancels every regular finite denominator. -/
theorem rightProduct_mul_rightSeries (a b q : ℂ)
    (hlocal : localDomain a b q)
    (hden : RightDenominatorAdmissible b q) :
    qPochhammerInfinity (-b * q) q * rightSeries a b q =
      extendedRightSeries a b q := by
  rw [rightSeries, extendedRightSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-b * q) q hlocal.1.1 (2 * n)
  have hdenn :
      RNotes.Upstream.finiteQPoch (-(b * q)) q (2 * n) ≠ 0 := by
    convert hden n using 1 <;> (try rfl)
    ring_nf
  rw [hsplit]
  unfold rightTerm extendedRightTerm
  field_simp [hdenn,
    finiteEulerPochhammer_ne_zero (q ^ 2)
      (Entry_1_4_14.norm_q_sq_lt_one q hlocal.1.1) n]

/-- On the fully regular local domain, the denominator-free theorem is
exactly the corrected formula printed by Andrews--Berndt. -/
theorem regularLocusIdentity (a b q : ℂ)
    (hlocal : localDomain a b q)
    (hleft : LeftDenominatorAdmissible a q)
    (hright : RightDenominatorAdmissible b q)
    (hmiddle : MiddleDenominatorAdmissible a q) :
    literalStatement a b q := by
  have hcorrected := correctedIdentity a b q hlocal
  have hleftBridge := leftProduct_mul_leftSeries a b q hlocal hleft
  have hrightBridge := rightProduct_mul_rightSeries a b q hlocal hright
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hlocal.1.1
  have hleftProduct := qPochhammerInfinity_ne_zero_of_finiteQPoch
    (a * q ^ 2) (q ^ 2) hq2 hleft
  have hmiddleProduct := qPochhammerInfinity_ne_zero_of_finiteQPoch
    (a * q) q hlocal.1.1 hmiddle
  rw [correctedStatement, ← hleftBridge, ← hrightBridge] at hcorrected
  rw [literalStatement]
  calc
    leftSeries a b q =
        (qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          leftSeries a b q) /
            qPochhammerInfinity (a * q ^ 2) (q ^ 2) := by
      field_simp [hleftProduct]
    _ = (qPochhammerInfinity (-a / b) (q ^ 2) *
          (qPochhammerInfinity (-b * q) q * rightSeries a b q)) /
            qPochhammerInfinity (a * q ^ 2) (q ^ 2) := by
      rw [hcorrected]
    _ = qPochhammerInfinity (-b * q) q /
          qPochhammerInfinity (a * q) q *
        (qPochhammerInfinity (-a / b) (q ^ 2) *
            qPochhammerInfinity (a * q) q /
            qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          rightSeries a b q) := by
      field_simp [hleftProduct, hmiddleProduct]

/-- The two finite-prefix bridges record the exact relation between the
source formula and its denominator-free core. -/
theorem relationToSource (a b q : ℂ)
    (hlocal : localDomain a b q)
    (hleft : LeftDenominatorAdmissible a q)
    (hright : RightDenominatorAdmissible b q) :
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) * leftSeries a b q =
        extendedLeftSeries a b q ∧
      qPochhammerInfinity (-b * q) q * rightSeries a b q =
        extendedRightSeries a b q :=
  ⟨leftProduct_mul_leftSeries a b q hlocal hleft,
    rightProduct_mul_rightSeries a b q hlocal hright⟩

end RNotes.PartII.Chapter01.Entry_1_4_18


