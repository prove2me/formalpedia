-- Prove2me | Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8
-- name    : RNotes_PartII_Chapter01_Entry_1_4_8
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:34:07.539467+00:00
-- url     : https://prove2.me/theorems/86338851-20c9-5215-b057-dce4fdcb3519
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_8
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_8` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 54 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_8 of the rnote repository at 163a232e.

import Definitions.hex_7a.hex_77.Def_RNotes_PartII_Chapter01_Entry_1_4_7
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.8

The printed identity separates a single transformed series into its even and
odd indices.  Two analytic qualifications are implicit in the source.  The
geometric variable is `a*q`, so the displayed right series requires
`‖a*q‖ < 1`; moreover, the finite products involving `b` may vanish.  We keep
the literal quotient formula on its regular locus and also prove the natural
extension obtained by cancelling each outside infinite product against its
corresponding finite denominator.

The proof of the extended identity expands the shifted products by Euler's
series and interchanges an absolutely convergent double sum.  Each column is
then summed by the q-binomial theorem.  Splitting the resulting unified series
by parity recovers the two branches printed in the book.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_8

open RNotes
open Filter
open scoped Topology

/-! ## Source and corrected formulations -/

/-- The chapter-wide convention `‖q‖ < 1`, which is the only bound stated
for Entry 1.4.8 itself. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The analytic domain on which the geometric right-hand series converges. -/
def correctedDomain (a q : ℂ) : Prop :=
  chapterDomain q ∧ ‖a * q‖ < 1

/-- Nonvanishing of both families of finite products occurring as printed
on the right side. -/
def DenominatorAdmissible (b q : ℂ) : Prop :=
  (∀ n : ℕ, RNotes.Upstream.finiteQPoch (-b * q) (q ^ 2) n ≠ 0) ∧
  (∀ n : ℕ, RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n ≠ 0)

/-- The quadratically decaying summand on the source left side. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q) q n * b ^ n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The source left series. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- The even summand exactly as printed, before multiplication by
`(-b*q;q²)_∞`. -/
noncomputable def printedEvenTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (a * q) ^ (2 * n) /
    (RNotes.Upstream.finiteQPoch q q (2 * n) *
      RNotes.Upstream.finiteQPoch (-b * q) (q ^ 2) n)

/-- The printed even series. -/
noncomputable def printedEvenSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, printedEvenTerm a b q n

/-- The odd summand exactly as printed, before multiplication by
`(-b*q²;q²)_∞`. -/
noncomputable def printedOddTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (a * q) ^ (2 * n + 1) /
    (RNotes.Upstream.finiteQPoch q q (2 * n + 1) *
      RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)

/-- The printed odd series. -/
noncomputable def printedOddSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, printedOddTerm a b q n

/-- Entry 1.4.8 in its literal quotient form.  This proposition is used only
together with the explicit convergence and denominator hypotheses below. -/
noncomputable def statement (a b q : ℂ) : Prop :=
  leftSeries a b q / qPochhammerInfinity (a * q) q =
    qPochhammerInfinity (-b * q) (q ^ 2) *
        printedEvenSeries a b q +
      qPochhammerInfinity (-b * q ^ 2) (q ^ 2) *
        printedOddSeries a b q

/-- Cancelling the finite `b`-denominator against the outside product leaves
the shifted product tail in the even summand.  This expression is defined and
summable for every complex `b`. -/
noncomputable def extendedEvenTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-b * q ^ (2 * n + 1)) (q ^ 2) *
    (a * q) ^ (2 * n) /
      RNotes.Upstream.finiteQPoch q q (2 * n)

/-- The denominator-free continuation of the even branch. -/
noncomputable def extendedEvenSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, extendedEvenTerm a b q n

/-- The shifted product tail obtained by cancelling the printed odd
denominator. -/
noncomputable def extendedOddTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-b * q ^ (2 * n + 2)) (q ^ 2) *
    (a * q) ^ (2 * n + 1) /
      RNotes.Upstream.finiteQPoch q q (2 * n + 1)

/-- The denominator-free continuation of the odd branch. -/
noncomputable def extendedOddSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, extendedOddTerm a b q n

/-- The corrected, denominator-cleared identity.  It is the form naturally
proved by the double-series argument and remains meaningful at exceptional
values of `b`. -/
noncomputable def crossMultipliedStatement (a b q : ℂ) : Prop :=
  leftSeries a b q =
    qPochhammerInfinity (a * q) q *
      (extendedEvenSeries a b q + extendedOddSeries a b q)

/-- The quotient version of the corrected identity. -/
noncomputable def correctedStatement (a b q : ℂ) : Prop :=
  leftSeries a b q / qPochhammerInfinity (a * q) q =
    extendedEvenSeries a b q + extendedOddSeries a b q

/-! ## The defect in the printed parameter domain -/

/-- The book's unrestricted `b` includes values for which a printed finite
denominator vanishes.  Here `q=1/2` and `b=-2` make
`(-b*q;q²)_1 = (1;q²)_1 = 0`. -/
theorem chapterDomain_not_denominatorAdmissible :
    ∃ b q : ℂ, chapterDomain q ∧ ¬ DenominatorAdmissible b q := by
  refine ⟨-2, (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [chapterDomain, Complex.norm_real]
  · intro h
    have hbad := h.1 1
    norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## Absolute convergence -/

/-- The source left series is absolutely summable for every `a,b` when
`‖q‖ < 1`; its quadratic q-power absorbs the exponential finite product and
the factor `b^n`. -/
theorem leftSeries_summable (a b q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm a b q) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans (hC 0)
  let R : ℝ := ‖a‖
  let K : ℝ := (1 + R * ‖q‖) * ‖b‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hmajor :
      Summable (fun n : ℕ =>
        C * (K ^ n *
          ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular K q hK0 hq).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hfinite :=
    EntirePochSeries.norm_finiteQPoch_parameter_le
      q q a R hq hR0 (by rfl) n
  have htail := Entry_1_4_6.norm_sqPower_le_triangularPower q hq n
  rw [leftTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
  calc
    ‖RNotes.Upstream.finiteQPoch (a * q) q n‖ * ‖b‖ ^ n *
          ‖q ^ (n ^ 2)‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
        ((1 + R * ‖q‖) ^ n * ‖b‖ ^ n) *
          ‖q ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (K ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by
      dsimp [K]
      rw [mul_pow]
      ring

/-- Euler's parameter series is absolutely summable on every complex
parameter when the base lies in the open unit disk. -/
theorem eulerParameterSeries_summable (Q c : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (Entry_1_4_6.eulerParameterTerm Q c) := by
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound Q Q hQ
      (eulerPochhammerInfinity_ne_zero Q hQ)
  have hC0 : 0 ≤ C :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch Q Q 0)⁻¹).trans (hC 0)
  have hmajor :
      Summable (fun n : ℕ =>
        C * (‖c‖ ^ n *
          ‖Q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular
      ‖c‖ Q (norm_nonneg c) hQ).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [Entry_1_4_6.eulerParameterTerm, div_eq_mul_inv,
    norm_mul, norm_mul, norm_pow]
  calc
    ‖c‖ ^ n * ‖Q ^ RNotesQseries.triangular n‖ *
          ‖(RNotes.Upstream.finiteQPoch Q Q n)⁻¹‖ ≤
        ‖c‖ ^ n * ‖Q ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (‖c‖ ^ n *
          ‖Q ^ RNotesQseries.triangular n‖) := by ring

/-! ## The absolutely convergent double series -/

/-- Before the parity split, the two continued branches are one series
indexed by `k`; its product parameter advances by one power of `q` at each
step. -/
noncomputable def unifiedTerm (a b q : ℂ) (k : ℕ) : ℂ :=
  qPochhammerInfinity (-b * q ^ (k + 1)) (q ^ 2) *
    qBinomialTerm 0 q (a * q) k

/-- The unified transformed series whose even and odd parts are the two
continued branches. -/
noncomputable def unifiedSeries (a b q : ℂ) : ℂ :=
  ∑' k : ℕ, unifiedTerm a b q k

/-- The double-series term obtained by expanding the shifted product in a
unified summand.  The first index is Euler's index and the second is the
q-binomial index. -/
noncomputable def doubleTerm (a b q : ℂ) (m k : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm (q ^ 2) (b / q) m *
    qBinomialTerm 0 q ((a * q) * q ^ m) k

/-- The mixed q-power can be assigned to either index.  This is the algebraic
step that changes rows of the double series into shifted Euler products. -/
theorem doubleTerm_rearrange (a b q : ℂ) (m k : ℕ) :
    doubleTerm a b q m k =
      qBinomialTerm 0 q (a * q) k *
        Entry_1_4_6.eulerParameterTerm
          (q ^ 2) ((b / q) * q ^ k) m := by
  unfold doubleTerm qBinomialTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, mul_pow]
  have hpower : (q ^ m) ^ k = (q ^ k) ^ m := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hpower]
  ring

/-- The double series is absolutely summable.  Euler's quadratic decay
controls its first index and `‖a*q‖ < 1` controls its second; the mixed power
of `q` only decreases the norm. -/
theorem doubleTerm_summable (a b q : ℂ)
    (hsource : correctedDomain a q) :
    Summable (Function.uncurry (doubleTerm a b q)) := by
  have hq := hsource.1
  have hq2 := Heine.norm_sq_lt_one q hq
  have hEuler := eulerParameterSeries_summable (q ^ 2) (b / q) hq2
  obtain ⟨C, hC⟩ := exists_qBinomialCoefficient_norm_bound 0 q hq
  have hC0 : 0 ≤ C :=
    (norm_nonneg (qBinomialCoefficient 0 q 0)).trans (hC 0)
  have hgeom : Summable (fun k : ℕ => C * ‖a * q‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * q)) hsource.2).mul_left C
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖Entry_1_4_6.eulerParameterTerm (q ^ 2) (b / q) p.1‖ *
          (C * ‖a * q‖ ^ p.2)) :=
    hEuler.norm.mul_of_nonneg hgeom
      (fun _ => norm_nonneg _)
      (fun k => mul_nonneg hC0 (pow_nonneg (norm_nonneg (a * q)) k))
  apply hmajor.of_norm_bounded
  rintro ⟨m, k⟩
  have hqpow : ‖q‖ ^ (m * k) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hargument : ‖(a * q) * q ^ m‖ ^ k ≤ ‖a * q‖ ^ k := by
    rw [norm_mul, norm_pow, mul_pow]
    calc
      ‖a * q‖ ^ k * (‖q‖ ^ m) ^ k =
          ‖a * q‖ ^ k * ‖q‖ ^ (m * k) := by rw [← pow_mul]
      _ ≤ ‖a * q‖ ^ k * 1 :=
        mul_le_mul_of_nonneg_left hqpow
          (pow_nonneg (norm_nonneg (a * q)) k)
      _ = ‖a * q‖ ^ k := by ring
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul,
    qBinomialTerm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hC k) hargument
      (pow_nonneg (norm_nonneg _) k) hC0)
    (norm_nonneg _)

/-- Summing a row of the double series gives the corresponding unified
shifted product. -/
theorem row_tsum_eq_unifiedTerm (a b q : ℂ)
    (hq : chapterDomain q) (k : ℕ) :
    (∑' m : ℕ, doubleTerm a b q m k) = unifiedTerm a b q k := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hparameter :
      -((b / q) * q ^ k) * q ^ 2 = -b * q ^ (k + 1) := by
    field_simp
    ring
  calc
    (∑' m : ℕ, doubleTerm a b q m k) =
        ∑' m : ℕ,
          qBinomialTerm 0 q (a * q) k *
            Entry_1_4_6.eulerParameterTerm
              (q ^ 2) ((b / q) * q ^ k) m :=
      tsum_congr (doubleTerm_rearrange a b q · k)
    _ = qBinomialTerm 0 q (a * q) k *
          Entry_1_4_6.eulerParameterSeries
            (q ^ 2) ((b / q) * q ^ k) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 q (a * q) k *
          qPochhammerInfinity
            (-((b / q) * q ^ k) * q ^ 2) (q ^ 2) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) ((b / q) * q ^ k) hq2]
    _ = unifiedTerm a b q k := by
      rw [hparameter]
      unfold unifiedTerm
      ring

/-- Euler's coefficient in the first index has the source's monomial
`b^m*q^(m²)` after cancelling the auxiliary division by `q`. -/
theorem eulerCoefficient_eq_source (b q : ℂ) (hq0 : q ≠ 0) (m : ℕ) :
    Entry_1_4_6.eulerParameterTerm (q ^ 2) (b / q) m =
      b ^ m * q ^ (m ^ 2) /
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m := by
  unfold Entry_1_4_6.eulerParameterTerm
  have htri := RNotesQseries.two_mul_triangular m
  rw [show (q ^ 2) ^ RNotesQseries.triangular m =
      q ^ (m * (m + 1)) by rw [← pow_mul, htri]]
  rw [div_pow]
  field_simp [hq0]
  ring_nf

/-- The q-binomial argument in each column remains in the open unit disk. -/
theorem norm_columnArgument_lt_one (a q : ℂ)
    (hsource : correctedDomain a q) (m : ℕ) :
    ‖(a * q) * q ^ m‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hpow : ‖q‖ ^ m ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  calc
    ‖a * q‖ * ‖q‖ ^ m ≤ ‖a * q‖ * 1 :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg (a * q))
    _ = ‖a * q‖ := by ring
    _ < 1 := hsource.2

/-- Multiplying a column sum by `(a*q;q)_∞` evaluates it to the corresponding
source summand.  The finite-prefix factorization supplies `(a*q;q)_m`, while
the q-binomial theorem kills the shifted product tail. -/
theorem column_product_eq_leftTerm (a b q : ℂ)
    (hsource : correctedDomain a q) (hq0 : q ≠ 0) (m : ℕ) :
    qPochhammerInfinity (a * q) q *
        (∑' k : ℕ, doubleTerm a b q m k) =
      leftTerm a b q m := by
  have hq := hsource.1
  let z : ℂ := (a * q) * q ^ m
  have hz : ‖z‖ < 1 := norm_columnArgument_lt_one a q hsource m
  have hbinomial := qBinomialTheorem_crossMultiplied 0 q z hq hz
  have hzeroProduct : qPochhammerInfinity (0 * z) q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzeroProduct] at hbinomial
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (a * q) q hq m
  have hzParameter : (a * q) * q ^ m = z := rfl
  rw [hzParameter] at hsplit
  have hEuler := eulerCoefficient_eq_source b q hq0 m
  have hcolumn :
      (∑' k : ℕ, doubleTerm a b q m k) =
        Entry_1_4_6.eulerParameterTerm (q ^ 2) (b / q) m *
          qBinomialSeries 0 q z := by
    rw [qBinomialSeries, ← tsum_mul_left]
    apply tsum_congr
    intro k
    rfl
  rw [hcolumn, hsplit, hEuler, leftTerm]
  calc
    RNotes.Upstream.finiteQPoch (a * q) q m *
          qPochhammerInfinity z q *
          (b ^ m * q ^ (m ^ 2) /
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m *
            qBinomialSeries 0 q z) =
        RNotes.Upstream.finiteQPoch (a * q) q m *
          (b ^ m * q ^ (m ^ 2) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m) *
          (qPochhammerInfinity z q * qBinomialSeries 0 q z) := by ring
    _ = RNotes.Upstream.finiteQPoch (a * q) q m *
          (b ^ m * q ^ (m ^ 2) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m) := by
      rw [hbinomial, mul_one]
    _ = RNotes.Upstream.finiteQPoch (a * q) q m * b ^ m *
          q ^ (m ^ 2) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m := by ring

/-! ## Parity split and denominator-cleared identity -/

/-- The even subsequence of the unified summand is the continued even
summand. -/
theorem unifiedTerm_even (a b q : ℂ) (n : ℕ) :
    unifiedTerm a b q (2 * n) = extendedEvenTerm a b q n := by
  unfold unifiedTerm extendedEvenTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [one_div]
  ring

/-- The odd subsequence of the unified summand is the continued odd
summand. -/
theorem unifiedTerm_odd (a b q : ℂ) (n : ℕ) :
    unifiedTerm a b q (2 * n + 1) = extendedOddTerm a b q n := by
  unfold unifiedTerm extendedOddTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [one_div]
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega]
  ring

/-- Absolute convergence of the unified transformed series follows by
summing the absolutely convergent double series row by row. -/
theorem unifiedSeries_summable (a b q : ℂ)
    (hsource : correctedDomain a q) :
    Summable (unifiedTerm a b q) := by
  have hdouble := doubleTerm_summable a b q hsource
  have hrows :
      Summable (fun k : ℕ => ∑' m : ℕ, doubleTerm a b q m k) :=
    hdouble.prod_symm.prod
  apply hrows.congr
  intro k
  exact row_tsum_eq_unifiedTerm a b q hsource.1 k

/-- The unified transformed series is the sum of its continued even and odd
branches. -/
theorem unifiedSeries_eq_extended (a b q : ℂ)
    (hsource : correctedDomain a q) :
    unifiedSeries a b q =
      extendedEvenSeries a b q + extendedOddSeries a b q := by
  have hu := unifiedSeries_summable a b q hsource
  have he : Summable (fun n : ℕ => unifiedTerm a b q (2 * n)) :=
    hu.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n : ℕ => unifiedTerm a b q (2 * n + 1)) :=
    hu.comp_injective (fun _ _ h => by omega)
  have hsplit := tsum_even_add_odd (f := unifiedTerm a b q) he ho
  rw [unifiedSeries, extendedEvenSeries, extendedOddSeries]
  calc
    (∑' k : ℕ, unifiedTerm a b q k) =
        (∑' n : ℕ, unifiedTerm a b q (2 * n)) +
          ∑' n : ℕ, unifiedTerm a b q (2 * n + 1) := hsplit.symm
    _ = (∑' n : ℕ, extendedEvenTerm a b q n) +
          ∑' n : ℕ, extendedOddTerm a b q n := by
      rw [tsum_congr (unifiedTerm_even a b q),
        tsum_congr (unifiedTerm_odd a b q)]

/-- The denominator-cleared Entry 1.4.8 identity away from the elementary
zero-base endpoint. -/
theorem crossMultiplied_of_q_ne_zero (a b q : ℂ)
    (hsource : correctedDomain a q) (hq0 : q ≠ 0) :
    crossMultipliedStatement a b q := by
  have hdouble := doubleTerm_summable a b q hsource
  have hcomm :
      (∑' m : ℕ, ∑' k : ℕ, doubleTerm a b q m k) =
        ∑' k : ℕ, ∑' m : ℕ, doubleTerm a b q m k :=
    hdouble.tsum_comm.symm
  have hrows :
      (∑' k : ℕ, ∑' m : ℕ, doubleTerm a b q m k) =
        unifiedSeries a b q := by
    rw [unifiedSeries]
    apply tsum_congr
    exact row_tsum_eq_unifiedTerm a b q hsource.1
  have hparity := unifiedSeries_eq_extended a b q hsource
  rw [crossMultipliedStatement]
  calc
    leftSeries a b q = ∑' m : ℕ, leftTerm a b q m := rfl
    _ = ∑' m : ℕ,
        qPochhammerInfinity (a * q) q *
          (∑' k : ℕ, doubleTerm a b q m k) := by
      apply tsum_congr
      intro m
      exact (column_product_eq_leftTerm a b q hsource hq0 m).symm
    _ = qPochhammerInfinity (a * q) q *
        (∑' m : ℕ, ∑' k : ℕ, doubleTerm a b q m k) := by
      rw [tsum_mul_left]
    _ = qPochhammerInfinity (a * q) q *
        (∑' k : ℕ, ∑' m : ℕ, doubleTerm a b q m k) := by rw [hcomm]
    _ = qPochhammerInfinity (a * q) q * unifiedSeries a b q := by
      rw [hrows]
    _ = qPochhammerInfinity (a * q) q *
        (extendedEvenSeries a b q + extendedOddSeries a b q) := by
      rw [hparity]

/-! ## The zero-base endpoint -/

/-- Every positive-index source-left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    leftTerm a b 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- The source-left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a b : ℂ) :
    leftSeries a b 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a b n

/-- The zero-base continued even summand is one at index zero and vanishes
thereafter. -/
theorem extendedEvenTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    extendedEvenTerm a b 0 (n + 1) = 0 := by
  have hpos : 2 * (n + 1) ≠ 0 := by omega
  simp [extendedEvenTerm, hpos]

/-- The continued even series has value one at zero base. -/
@[simp] theorem extendedEvenSeries_q_zero (a b : ℂ) :
    extendedEvenSeries a b 0 = 1 := by
  rw [extendedEvenSeries, tsum_eq_single 0]
  · simp [extendedEvenTerm, qPochhammerInfinity, qPochhammerFactor]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact extendedEvenTerm_q_zero_succ a b n

/-- Every continued odd summand vanishes at zero base. -/
theorem extendedOddTerm_q_zero (a b : ℂ) (n : ℕ) :
    extendedOddTerm a b 0 n = 0 := by
  simp [extendedOddTerm]

/-- The continued odd series vanishes at zero base. -/
@[simp] theorem extendedOddSeries_q_zero (a b : ℂ) :
    extendedOddSeries a b 0 = 0 := by
  rw [extendedOddSeries]
  simp_rw [extendedOddTerm_q_zero]
  exact tsum_zero

/-- The denominator-cleared identity at the zero-base endpoint. -/
theorem crossMultiplied_q_zero (a b : ℂ) :
    crossMultipliedStatement a b 0 := by
  simp [crossMultipliedStatement, qPochhammerInfinity, qPochhammerFactor]

/-- The corrected denominator-cleared identity holds for every complex `b`
on its exact convergence domain. -/
theorem crossMultiplied (a b q : ℂ)
    (hsource : correctedDomain a q) :
    crossMultipliedStatement a b q := by
  by_cases hq0 : q = 0
  · subst q
    exact crossMultiplied_q_zero a b
  · exact crossMultiplied_of_q_ne_zero a b q hsource hq0

/-! ## Quotient theorem and comparison with the printed formula -/

/-- The product divided out on the corrected domain is nonzero. -/
theorem leftProduct_ne_zero (a q : ℂ) (hsource : correctedDomain a q) :
    qPochhammerInfinity (a * q) q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_norm_lt_one
    (a * q) q hsource.2 hsource.1

/-- Division by the nonzero left product converts the denominator-cleared
identity into the corrected quotient identity. -/
theorem correctedIdentity (a b q : ℂ)
    (hsource : correctedDomain a q) :
    correctedStatement a b q := by
  rw [correctedStatement]
  apply (div_eq_iff (leftProduct_ne_zero a q hsource)).mpr
  first | exact crossMultiplied a b q hsource
        | (have hsimpa_aux := crossMultiplied a b q hsource; simp [mul_comm, crossMultipliedStatement] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := crossMultiplied a b q hsource; simp [mul_comm, crossMultipliedStatement] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta mul_comm; simpa [mul_comm, crossMultipliedStatement] using crossMultiplied a b q hsource)
        | (delta crossMultipliedStatement; simpa [mul_comm, crossMultipliedStatement] using crossMultiplied a b q hsource)
        | simpa [mul_comm, crossMultipliedStatement] using crossMultiplied a b q hsource

/-- On the regular locus, both infinite products that multiply the printed
right series are nonzero. -/
theorem printedProducts_ne_zero (b q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible b q) :
    qPochhammerInfinity (-b * q) (q ^ 2) ≠ 0 ∧
      qPochhammerInfinity (-b * q ^ 2) (q ^ 2) ≠ 0 := by
  have hq2 := Heine.norm_sq_lt_one q hq
  exact ⟨
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-b * q) (q ^ 2) hq2 hden.1,
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-b * q ^ 2) (q ^ 2) hq2 hden.2⟩

/-- Finite-prefix factorization cancels the printed even denominator and
leaves precisely the continued even summand. -/
theorem printedEvenTerm_product (a b q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible b q) (n : ℕ) :
    qPochhammerInfinity (-b * q) (q ^ 2) *
        printedEvenTerm a b q n =
      extendedEvenTerm a b q n := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (-b * q) (q ^ 2) hq2 n
  have hparameter :
      (-b * q) * (q ^ 2) ^ n = -b * q ^ (2 * n + 1) := by
    rw [← pow_mul]
    ring
  rw [hparameter] at hsplit
  rw [hsplit]
  have hbden :
      RNotes.Upstream.finiteQPoch (-(b * q)) (q ^ 2) n ≠ 0 := by
    simpa [neg_mul] using hden.1 n
  have hqden := finiteEulerPochhammer_ne_zero q hq (2 * n)
  unfold printedEvenTerm extendedEvenTerm
  field_simp [hbden, hqden]

/-- The analogous cancellation for the printed odd denominator. -/
theorem printedOddTerm_product (a b q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible b q) (n : ℕ) :
    qPochhammerInfinity (-b * q ^ 2) (q ^ 2) *
        printedOddTerm a b q n =
      extendedOddTerm a b q n := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (-b * q ^ 2) (q ^ 2) hq2 n
  have hparameter :
      (-b * q ^ 2) * (q ^ 2) ^ n = -b * q ^ (2 * n + 2) := by
    rw [← pow_mul]
    ring
  rw [hparameter] at hsplit
  rw [hsplit]
  have hbden :
      RNotes.Upstream.finiteQPoch (-(b * q ^ 2)) (q ^ 2) n ≠ 0 := by
    simpa only [neg_mul] using hden.2 n
  have hqden := finiteEulerPochhammer_ne_zero q hq (2 * n + 1)
  unfold printedOddTerm extendedOddTerm
  field_simp [hbden, hqden]

/-- The continued even series is exactly the product-weighted printed even
series wherever the latter has no poles. -/
theorem printedEvenSeries_product (a b q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible b q) :
    qPochhammerInfinity (-b * q) (q ^ 2) *
        printedEvenSeries a b q =
      extendedEvenSeries a b q := by
  rw [printedEvenSeries, extendedEvenSeries, ← tsum_mul_left]
  exact tsum_congr (printedEvenTerm_product a b q hq hden)

/-- The continued odd series is exactly the product-weighted printed odd
series on the regular locus. -/
theorem printedOddSeries_product (a b q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible b q) :
    qPochhammerInfinity (-b * q ^ 2) (q ^ 2) *
        printedOddSeries a b q =
      extendedOddSeries a b q := by
  rw [printedOddSeries, extendedOddSeries, ← tsum_mul_left]
  exact tsum_congr (printedOddTerm_product a b q hq hden)

/-- The continued even branch is absolutely summable throughout the
corrected domain, including the zero-base endpoint. -/
theorem extendedEvenSeries_summable (a b q : ℂ)
    (hsource : correctedDomain a q) :
    Summable (extendedEvenTerm a b q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact extendedEvenTerm_q_zero_succ a b n
  · have hu := unifiedSeries_summable a b q hsource
    have he : Summable (fun n : ℕ => unifiedTerm a b q (2 * n)) :=
      hu.comp_injective (fun _ _ h => by omega)
    exact he.congr (unifiedTerm_even a b q)

/-- The continued odd branch is absolutely summable throughout the corrected
domain. -/
theorem extendedOddSeries_summable (a b q : ℂ)
    (hsource : correctedDomain a q) :
    Summable (extendedOddTerm a b q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := ∅)
    intro n _hn
    exact extendedOddTerm_q_zero a b n
  · have hu := unifiedSeries_summable a b q hsource
    have ho : Summable (fun n : ℕ => unifiedTerm a b q (2 * n + 1)) :=
      hu.comp_injective (fun _ _ h => by omega)
    exact ho.congr (unifiedTerm_odd a b q)

/-- On the regular locus the printed even series is absolutely summable. -/
theorem printedEvenSeries_summable (a b q : ℂ)
    (hsource : correctedDomain a q) (hden : DenominatorAdmissible b q) :
    Summable (printedEvenTerm a b q) := by
  let P : ℂ := qPochhammerInfinity (-b * q) (q ^ 2)
  have hP : P ≠ 0 := (printedProducts_ne_zero b q hsource.1 hden).1
  have hext := (extendedEvenSeries_summable a b q hsource).mul_left P⁻¹
  apply hext.congr
  intro n
  have hbridge := printedEvenTerm_product a b q hsource.1 hden n
  have hbridgeP : P * printedEvenTerm a b q n =
      extendedEvenTerm a b q n := by
    simpa only [P] using hbridge
  apply mul_left_cancel₀ hP
  calc
    P * (P⁻¹ * extendedEvenTerm a b q n) =
        extendedEvenTerm a b q n := by
      rw [← mul_assoc, mul_inv_cancel₀ hP, one_mul]
    _ = P * printedEvenTerm a b q n := hbridgeP.symm

/-- On the regular locus the printed odd series is absolutely summable. -/
theorem printedOddSeries_summable (a b q : ℂ)
    (hsource : correctedDomain a q) (hden : DenominatorAdmissible b q) :
    Summable (printedOddTerm a b q) := by
  let P : ℂ := qPochhammerInfinity (-b * q ^ 2) (q ^ 2)
  have hP : P ≠ 0 := (printedProducts_ne_zero b q hsource.1 hden).2
  have hext := (extendedOddSeries_summable a b q hsource).mul_left P⁻¹
  apply hext.congr
  intro n
  have hbridge := printedOddTerm_product a b q hsource.1 hden n
  have hbridgeP : P * printedOddTerm a b q n =
      extendedOddTerm a b q n := by
    simpa only [P] using hbridge
  apply mul_left_cancel₀ hP
  calc
    P * (P⁻¹ * extendedOddTerm a b q n) =
        extendedOddTerm a b q n := by
      rw [← mul_assoc, mul_inv_cancel₀ hP, one_mul]
    _ = P * printedOddTerm a b q n := hbridgeP.symm

/-- On the explicit regular locus, the continued branches coincide with the
two product-weighted series in the source.  This records precisely how the
corrected identity specializes back to the printed notation. -/
theorem relationToPrintedFormula (a b q : ℂ)
    (hsource : correctedDomain a q) (hden : DenominatorAdmissible b q) :
    extendedEvenSeries a b q =
        qPochhammerInfinity (-b * q) (q ^ 2) *
          printedEvenSeries a b q ∧
      extendedOddSeries a b q =
        qPochhammerInfinity (-b * q ^ 2) (q ^ 2) *
          printedOddSeries a b q := by
  exact ⟨
    (printedEvenSeries_product a b q hsource.1 hden).symm,
    (printedOddSeries_product a b q hsource.1 hden).symm⟩

/-- Entry 1.4.8 exactly as printed, with the missing convergence and
finite-denominator conditions made explicit. -/
theorem regularLocusIdentity (a b q : ℂ)
    (hsource : correctedDomain a q) (hden : DenominatorAdmissible b q) :
    statement a b q := by
  have hcorrected := correctedIdentity a b q hsource
  rw [correctedStatement] at hcorrected
  rw [statement,
    printedEvenSeries_product a b q hsource.1 hden,
    printedOddSeries_product a b q hsource.1 hden]
  exact hcorrected

end RNotes.PartII.Chapter01.Entry_1_4_8


