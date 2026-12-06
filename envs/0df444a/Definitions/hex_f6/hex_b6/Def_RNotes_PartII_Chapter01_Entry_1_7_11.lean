-- Prove2me | Definitions.hex_f6.hex_b6.Def_RNotes_PartII_Chapter01_Entry_1_7_11
-- name    : RNotes_PartII_Chapter01_Entry_1_7_11
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:24:28.351498+00:00
-- url     : https://prove2.me/theorems/f6b6ee87-be23-5bda-b87e-8a297c9f36cb
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_11
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_11` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_11 of the rnote repository at 10f18208.

import Definitions.hex_92.hex_0e.Def_RNotes_PartII_Chapter01_Entry_1_7_10
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.11

Entry 1.7.11, notebook page 41 and printed page 36, states

    sum n>=0 (-1)^n (q;q^2)_n q^(n^2) / (q^2;q^2)_n
      = psi(q^4) / f(q,q^7).

The source sets `h=1`, replaces the base by `q^2`, takes
`a=q/t`, `b=q`, `c=0` in Heine's transformation, and lets `t` tend to
zero.  We make this endpoint literal: the limiting coefficients form an
absolutely summable double series.  Summing its rows gives the printed left
side; summing its columns gives

    (q;q^2)_infinity^2 * sum n>=0 q^n/(q;q)_(2n).

The auxiliary sum is equation (1.7.17), already proved in Entry 1.7.8 by an
even-index projection.  The final simplification uses two Jacobi products,
Gauss's elementary product for `psi`, and only even--odd/sign-pair product
factorizations.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_11

open RNotes
open scoped Topology

/-- The standing analytic domain in Part II, Chapter 1: the base `q` lies in
the open unit disk.  It supplies convergence of the q-series and
nonvanishing of all Euler denominators occurring in the printed identity. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The `n`th source summand in Entry 1.7.11.  Its numerator contains the
odd-power prefix `(q;q^2)_n` and the quadratic weight `q^(n^2)`; the even
Euler prefix in the denominator is nonzero on `chapterDomain`. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch q (q ^ 2) n *
      q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The analytic left side of Entry 1.7.11, represented as the tsum of
`leftTerm`.  Convergence is derived from the absolutely summable finite-Heine
endpoint kernel below rather than inserted as a hypothesis. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The normalized source claim: the left series equals
`psi(q^4)/f(q,q^7)`.  The denominator's nonvanishing is proved separately,
so this definition records the ordinary quotient semantics of the book and
does not rely on Lean's totalized division at a zero. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q =
    Entry_1_6_6.psi (q ^ 4) / ramanujanTheta q (q ^ 7)

/-- Passing to the standard-Heine base `q^2` preserves the open-unit-disk
condition.  This lemma feeds every Euler and q-binomial convergence theorem
used in the endpoint calculation. -/
theorem norm_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hq

/-! ## The finite Heine endpoint as a double series -/

/-- The homogeneous endpoint of `(q/t;q^2)_n t^n` as `t -> 0`, encoded as an
Euler coefficient of base `q^2`.  The coordinate `-q⁻¹` is used only for the
nonzero-base branch; `endpointCoefficient_eq_source` eliminates it before
the kernel is related to the source, and `q=0` is evaluated separately. -/
noncomputable def endpointCoefficient (q : ℂ) (n : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q⁻¹) n

/-- The two-index kernel left after expanding the zero-parameter q-binomial
factor in the Heine endpoint.  Its rows recover the printed left series,
whereas its columns recover the even-denominator auxiliary series from
equation (1.7.17). -/
noncomputable def endpointDoubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  endpointCoefficient q n * qBinomialTerm 0 (q ^ 2) q m *
    (q ^ 2) ^ (n * m)

/-- For `q != 0`, the Euler endpoint coefficient reduces to the source's
explicit factor `(-1)^n q^(n^2)/(q^2;q^2)_n`.  Exponent arithmetic cancels
the temporary inverse of `q`; this is the algebraic bridge replacing the
book's informal coefficientwise `t -> 0` substitution. -/
theorem endpointCoefficient_eq_source (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    endpointCoefficient q n =
      (-1 : ℂ) ^ n * q ^ (n ^ 2) /
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  unfold endpointCoefficient Entry_1_4_6.eulerParameterTerm
  have htri := RNotesQseries.two_mul_triangular n
  rw [show (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (n * (n + 1)) by rw [← pow_mul, htri]]
  rw [neg_pow, inv_pow]
  have hexponent : n * (n + 1) = n ^ 2 + n := by ring
  rw [hexponent, pow_add]
  field_simp [pow_ne_zero n hq0]

set_option maxHeartbeats 800000

/-- The endpoint kernel is absolutely summable on `ℕ × ℕ`.  An entire Euler
sequence and a convergent q-binomial sequence provide a separated product
majorant, and the mixed factor `(q^2)^(n*m)` has norm at most one.  This is
the analytic certificate permitting Fubini in `sourceTransformation`. -/
theorem endpointDoubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (endpointDoubleTerm q)) := by
  have hq2 := norm_sq_lt_one q hq
  have hfirst := Entry_1_4_8.eulerParameterSeries_summable
    (q ^ 2) (-q⁻¹) hq2
  have hsecond := qBinomialSeries_summable 0 (q ^ 2) q hq2 hq
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖endpointCoefficient q p.1‖ *
          ‖qBinomialTerm 0 (q ^ 2) q p.2‖) :=
    hfirst.norm.mul_of_nonneg hsecond.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  rw [Function.uncurry_apply_pair, endpointDoubleTerm,
    norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (endpointCoefficient q n))
        (norm_nonneg (qBinomialTerm 0 (q ^ 2) q m))))

set_option maxHeartbeats 200000

/-- With `n` fixed, the mixed power can be absorbed into the q-binomial
variable, changing `q` to `q*(q^2)^n`.  This elementary reassociation puts a
row in the exact form required by the analytic q-binomial theorem. -/
theorem endpointDoubleTerm_eq_row (q : ℂ) (n m : ℕ) :
    endpointDoubleTerm q n m =
      endpointCoefficient q n *
        qBinomialTerm 0 (q ^ 2) (q * (q ^ 2) ^ n) m := by
  unfold endpointDoubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Multiplying a row sum by `(q;q^2)_infinity` yields the corresponding
source summand.  The q-binomial theorem evaluates the row, after which the
finite-prefix split of the global odd product cancels the shifted tail. -/
theorem endpointRow_product_eq_leftTerm
    (q : ℂ) (n : ℕ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q ^ 2) *
        (∑' m : ℕ, endpointDoubleTerm q n m) =
      leftTerm q n := by
  have hq2 := norm_sq_lt_one q hq
  let z : ℂ := q * (q ^ 2) ^ n
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_mul, norm_pow]
    have hp : ‖q ^ 2‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
    calc
      ‖q‖ * ‖q ^ 2‖ ^ n ≤ ‖q‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg q)
      _ = ‖q‖ := by ring
      _ < 1 := hq
  have hbinomial := qBinomialTheorem_crossMultiplied 0 (q ^ 2) z hq2 hz
  have hbinomial' :
      qPochhammerInfinity z (q ^ 2) *
          qBinomialSeries 0 (q ^ 2) z = 1 := by
    simpa [qPochhammerInfinity, qPochhammerFactor] using hbinomial
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    q (q ^ 2) hq2 n
  have hrow :
      (∑' m : ℕ, endpointDoubleTerm q n m) =
        endpointCoefficient q n * qBinomialSeries 0 (q ^ 2) z := by
    rw [qBinomialSeries, ← tsum_mul_left]
    exact tsum_congr fun m => by
      simpa [z] using endpointDoubleTerm_eq_row q n m
  rw [hrow, hsplit, endpointCoefficient_eq_source q hq0 n]
  unfold leftTerm
  rw [show q * (q ^ 2) ^ n = z by rfl]
  calc
    RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          qPochhammerInfinity z (q ^ 2) *
          ((-1 : ℂ) ^ n * q ^ (n ^ 2) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              qBinomialSeries 0 (q ^ 2) z) =
        (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch q (q ^ 2) n *
            q ^ (n ^ 2) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            (qPochhammerInfinity z (q ^ 2) *
              qBinomialSeries 0 (q ^ 2) z) := by ring
    _ = (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          q ^ (n ^ 2) /
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [hbinomial', mul_one]

/-- With `m` fixed, the mixed power shifts the Euler parameter from `-q⁻¹`
to `-q⁻¹*(q^2)^m`.  This is the columnwise normal form from which Euler's
product theorem produces the tail beginning at the odd exponent `2m+1`. -/
theorem endpointDoubleTerm_eq_column (q : ℂ) (n m : ℕ) :
    endpointDoubleTerm q n m =
      qBinomialTerm 0 (q ^ 2) q m *
        Entry_1_4_6.eulerParameterTerm (q ^ 2)
          ((-q⁻¹) * (q ^ 2) ^ m) n := by
  unfold endpointDoubleTerm endpointCoefficient qBinomialTerm
    Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Euler's product theorem sums a column to the shifted odd product
`(q^(2m+1);q^2)_infinity`, multiplied by the fixed q-binomial coefficient.
The next lemma cancels this tail against the global odd product. -/
theorem endpointColumn_eq (q : ℂ) (m : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑' n : ℕ, endpointDoubleTerm q n m) =
      qBinomialTerm 0 (q ^ 2) q m *
        qPochhammerInfinity (q * (q ^ 2) ^ m) (q ^ 2) := by
  have hq2 := norm_sq_lt_one q hq
  have hparameter :
      -(((-q⁻¹) * (q ^ 2) ^ m)) * (q ^ 2) =
        q * (q ^ 2) ^ m := by
    field_simp [hq0]
  calc
    (∑' n : ℕ, endpointDoubleTerm q n m) =
        ∑' n : ℕ, qBinomialTerm 0 (q ^ 2) q m *
          Entry_1_4_6.eulerParameterTerm (q ^ 2)
            ((-q⁻¹) * (q ^ 2) ^ m) n :=
      tsum_congr (endpointDoubleTerm_eq_column q · m)
    _ = qBinomialTerm 0 (q ^ 2) q m *
        Entry_1_4_6.eulerParameterSeries (q ^ 2)
          ((-q⁻¹) * (q ^ 2) ^ m) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 (q ^ 2) q m *
        qPochhammerInfinity
          (-(((-q⁻¹) * (q ^ 2) ^ m)) * (q ^ 2)) (q ^ 2) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) (((-q⁻¹) * (q ^ 2) ^ m)) hq2]
    _ = qBinomialTerm 0 (q ^ 2) q m *
        qPochhammerInfinity (q * (q ^ 2) ^ m) (q ^ 2) := by
      rw [hparameter]

/-- Finite-prefix factorization turns a complete column into
`(q;q^2)_infinity` times the `m`th summand of equation (1.7.17).  Odd/even
factorization of `(q;q)_(2m)` supplies the exact denominator and connects the
Heine kernel to Entry 1.7.8's even-index projection theorem. -/
theorem endpointColumn_eq_evenDenominatorTerm
    (q : ℂ) (m : ℕ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑' n : ℕ, endpointDoubleTerm q n m) =
      qPochhammerInfinity q (q ^ 2) *
        Entry_1_7_8.evenDenominatorTerm q m := by
  have hq2 := norm_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    q (q ^ 2) hq2 m
  have hOdd := Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    q (q ^ 2) hq hq2 m
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 m
  rw [endpointColumn_eq q m hq hq0, hsplit]
  unfold qBinomialTerm qBinomialCoefficient
    Entry_1_7_8.evenDenominatorTerm
  rw [Entry_1_3_2.finiteQPoch_zero_parameter,
    Entry_1_4_2.finite_euler_even_odd]
  field_simp [hOdd, hEuler]

/-- The source's limiting standard-Heine transformation in a literal,
denominator-free form.  Absolute summability permits Fubini: summing rows
gives `leftSeries`, while summing columns gives
`(q;q^2)_infinity^2` times the even-denominator series.  Thus no expression
containing `q/t` is evaluated at `t=0`. -/
theorem sourceTransformation (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    leftSeries q =
      qPochhammerInfinity q (q ^ 2) ^ 2 *
        Entry_1_7_8.evenDenominatorSeries q := by
  have hdouble := endpointDoubleTerm_summable q hq
  calc
    leftSeries q =
        ∑' n : ℕ, qPochhammerInfinity q (q ^ 2) *
          (∑' m : ℕ, endpointDoubleTerm q n m) := by
      rw [leftSeries]
      exact tsum_congr fun n => (endpointRow_product_eq_leftTerm q n hq hq0).symm
    _ = qPochhammerInfinity q (q ^ 2) *
        (∑' n : ℕ, ∑' m : ℕ, endpointDoubleTerm q n m) := by
      rw [tsum_mul_left]
    _ = qPochhammerInfinity q (q ^ 2) *
        (∑' m : ℕ, ∑' n : ℕ, endpointDoubleTerm q n m) := by
      rw [hdouble.tsum_comm]
    _ = qPochhammerInfinity q (q ^ 2) *
        (∑' m : ℕ, qPochhammerInfinity q (q ^ 2) *
          Entry_1_7_8.evenDenominatorTerm q m) := by
      congr 1
      exact tsum_congr fun m => endpointColumn_eq_evenDenominatorTerm q m hq hq0
    _ = qPochhammerInfinity q (q ^ 2) ^ 2 *
        Entry_1_7_8.evenDenominatorSeries q := by
      rw [Entry_1_7_8.evenDenominatorSeries, tsum_mul_left]
      ring

/-! ## Elementary theta-product simplification -/

/-- Jacobi's product for `f(q^3,q^5)`, normalized to base `q^8`.  Its two
parameter factors represent the odd residue classes `3` and `5` modulo
eight; this normalization makes the later residue-class multiplication
transparent. -/
theorem theta35_eq_product (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (q ^ 3) (q ^ 5) =
      qPochhammerInfinity (-q ^ 3) (q ^ 8) *
        qPochhammerInfinity (-q ^ 5) (q ^ 8) *
          qPochhammerInfinity (q ^ 8) (q ^ 8) := by
  have hq8 : ‖q ^ 8‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have htheta := ramanujanTheta_eq_thetaProduct
    (q ^ 3) (q ^ 5) (pow_ne_zero 3 hq0) (pow_ne_zero 5 hq0) (by
      simpa [show q ^ 3 * q ^ 5 = q ^ 8 by ring] using hq8)
  rw [htheta, ramanujanThetaProduct]
  congr 1 <;> ring_nf

/-- Jacobi's product for `f(q,q^7)`, normalized to base `q^8`.  Together
with `theta35_eq_product`, its parameter factors provide the remaining odd
residue classes `1` and `7` modulo eight. -/
theorem theta17_eq_product (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta q (q ^ 7) =
      qPochhammerInfinity (-q) (q ^ 8) *
        qPochhammerInfinity (-q ^ 7) (q ^ 8) *
          qPochhammerInfinity (q ^ 8) (q ^ 8) := by
  have hq8 : ‖q ^ 8‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have htheta := ramanujanTheta_eq_thetaProduct
    q (q ^ 7) hq0 (pow_ne_zero 7 hq0) (by
      simpa [show q * q ^ 7 = q ^ 8 by ring] using hq8)
  rw [htheta, ramanujanThetaProduct]
  congr 1 <;> ring_nf

/-- Multiplying the two theta products enumerates all four odd residue
classes modulo eight.  Repeated even--odd splitting merges those four
progressions into `(-q;q^2)_infinity`, leaving the two common base-`q^8`
Euler factors.  This is the finite residue mechanism behind the final
Göllnitz--Gordon product simplification. -/
theorem theta_pair_product (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (q ^ 3) (q ^ 5) * ramanujanTheta q (q ^ 7) =
      qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (q ^ 8) (q ^ 8) ^ 2 := by
  have hq2 := norm_sq_lt_one q hq
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hfirst := qPochhammerInfinity_even_odd (-q) (q ^ 2) hq2
  have hfirst' :
      qPochhammerInfinity (-q) (q ^ 2) =
        qPochhammerInfinity (-q) (q ^ 4) *
          qPochhammerInfinity (-q ^ 3) (q ^ 4) := by
    convert hfirst using 1 <;> (try rfl)
    all_goals ring_nf
  have hsecond := qPochhammerInfinity_even_odd (-q) (q ^ 4) hq4
  have hsecond' :
      qPochhammerInfinity (-q) (q ^ 4) =
        qPochhammerInfinity (-q) (q ^ 8) *
          qPochhammerInfinity (-q ^ 5) (q ^ 8) := by
    convert hsecond using 1 <;> (try rfl)
    all_goals ring_nf
  have hthird := qPochhammerInfinity_even_odd (-q ^ 3) (q ^ 4) hq4
  have hthird' :
      qPochhammerInfinity (-q ^ 3) (q ^ 4) =
        qPochhammerInfinity (-q ^ 3) (q ^ 8) *
          qPochhammerInfinity (-q ^ 7) (q ^ 8) := by
    convert hthird using 1 <;> (try rfl)
    all_goals ring_nf
  rw [theta35_eq_product q hq hq0, theta17_eq_product q hq hq0,
    hfirst', hsecond', hthird']
  ring

/-- The product identity completing the source simplification.  The proof
combines the odd-residue enumeration in `theta_pair_product`, sign-pairs the
positive and negative odd products, splits the remaining Euler products by
parity, and invokes the elementary Gauss product for `psi(q^4)`.  It is the
shared product bridge for Entries 1.7.11 and 1.7.12. -/
theorem final_product_bridge (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q ^ 2) ^ 2 *
        ramanujanTheta (q ^ 3) (q ^ 5) *
          ramanujanTheta q (q ^ 7) =
      qPochhammerInfinity q q * Entry_1_6_6.psi (q ^ 4) := by
  have hq2 := norm_sq_lt_one q hq
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have htheta := theta_pair_product q hq hq0
  have hoddSign := qPochhammerInfinity_mul_neg q (q ^ 2) hq2
  have hoddSign' :
      qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 4) := by
    convert hoddSign using 1 <;> (try rfl)
    all_goals ring_nf
  have hqSplit := qPochhammerInfinity_even_odd q q hq
  have hqSplit' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    convert hqSplit using 1 <;> (try rfl)
    all_goals ring_nf
  have hq2Split := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 2) hq2
  have hq2Split' :
      qPochhammerInfinity (q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    convert hq2Split using 1 <;> (try rfl)
    all_goals ring_nf
  have hfourSign := qPochhammerInfinity_mul_neg (q ^ 4) (q ^ 4) hq4
  have hfourSign' :
      qPochhammerInfinity (q ^ 4) (q ^ 4) *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) =
        qPochhammerInfinity (q ^ 8) (q ^ 8) := by
    convert hfourSign using 1 <;> (try rfl)
    all_goals ring_nf
  have hpsi := Entry_1_6_6.psi_eq_gaussProduct (q ^ 4) hq4
  have hpsi' :
      Entry_1_6_6.psi (q ^ 4) =
        qPochhammerInfinity (q ^ 8) (q ^ 8) *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) := by
    convert hpsi using 1 <;> (try rfl)
    all_goals ring_nf
  rw [show qPochhammerInfinity q (q ^ 2) ^ 2 *
          ramanujanTheta (q ^ 3) (q ^ 5) * ramanujanTheta q (q ^ 7) =
        qPochhammerInfinity q (q ^ 2) ^ 2 *
          (ramanujanTheta (q ^ 3) (q ^ 5) *
            ramanujanTheta q (q ^ 7)) by ring,
    htheta, hpsi', hqSplit', hq2Split']
  calc
    qPochhammerInfinity q (q ^ 2) ^ 2 *
          (qPochhammerInfinity (-q) (q ^ 2) *
            qPochhammerInfinity (q ^ 8) (q ^ 8) ^ 2) =
        qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (-q) (q ^ 2)) *
              qPochhammerInfinity (q ^ 8) (q ^ 8) ^ 2 := by ring
    _ = qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 4) *
            qPochhammerInfinity (q ^ 8) (q ^ 8) ^ 2 := by
      rw [hoddSign']
    _ = (qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity (q ^ 2) (q ^ 4) *
            qPochhammerInfinity (q ^ 4) (q ^ 4))) *
          (qPochhammerInfinity (q ^ 8) (q ^ 8) *
            qPochhammerInfinity (-q ^ 4) (q ^ 4)) := by
      rw [← hfourSign']
      ring

/-! ## The printed quotient identity -/

/-- At the degenerate base `q=0`, the zeroth source summand is one and every
positive-index summand vanishes through the factor `q^(n^2)`.  This closes
the endpoint excluded by the inverse coordinate in `endpointCoefficient`. -/
theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hsquare : 0 < n ^ 2 := pow_pos hnpos 2
    have hpow : (0 : ℂ) ^ (n ^ 2) = 0 := zero_pow (Nat.ne_of_gt hsquare)
    unfold leftTerm
    rw [hpow]
    ring

/-- The theta denominator `f(q,q^7)` is nonzero throughout the chapter disk.
For nonzero `q`, Jacobi's product expresses it as three nonvanishing
q-Pochhammer products of base `q^8`; the zero base is evaluated directly.
This theorem legitimizes division in the final printed formula. -/
theorem theta17_ne_zero (q : ℂ) (hq : chapterDomain q) :
    ramanujanTheta q (q ^ 7) ≠ 0 := by
  by_cases hq0 : q = 0
  · subst q
    rw [show (0 : ℂ) ^ 7 = 0 by norm_num, ramanujanTheta_right_zero]
    norm_num
  · have hq8 : ‖q ^ 8‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    rw [theta17_eq_product q hq hq0]
    exact mul_ne_zero
      (mul_ne_zero
        (qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-q) (q ^ 8) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq8)
        (qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-q ^ 7) (q ^ 8) (by
            rw [norm_neg, norm_pow]
            exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) hq8))
      (eulerPochhammerInfinity_ne_zero (q ^ 8) hq8)

/-- A source-fidelity certificate for Entry 1.7.11.  The conjuncts record,
in source order, the finite Heine endpoint, equation (1.7.17) from Entry
1.7.8, and the final pair of Jacobi products.  The formal proof departs from
the printed route only by replacing its `t -> 0` substitution with the
absolutely summable endpoint kernel. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    leftSeries q =
        qPochhammerInfinity q (q ^ 2) ^ 2 *
          Entry_1_7_8.evenDenominatorSeries q ∧
      qPochhammerInfinity q q *
          Entry_1_7_8.evenDenominatorSeries q =
        ramanujanTheta (q ^ 3) (q ^ 5) ∧
      qPochhammerInfinity q (q ^ 2) ^ 2 *
          ramanujanTheta (q ^ 3) (q ^ 5) *
            ramanujanTheta q (q ^ 7) =
        qPochhammerInfinity q q * Entry_1_6_6.psi (q ^ 4) := by
  exact ⟨sourceTransformation q hq hq0,
    Entry_1_7_8.evenDenominatorIdentity q hq,
    final_product_bridge q hq hq0⟩

/-- Entry 1.7.11 on the complete chapter domain.  For nonzero `q`, the proof
combines the endpoint transformation, even-index projection, and product
bridge, then cancels the proved-nonzero theta denominator.  A direct
evaluation at `q=0` removes the only temporary exceptional parameter. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    rw [statement, leftSeries_zero,
      show (0 : ℂ) ^ 4 = 0 by norm_num,
      show (0 : ℂ) ^ 7 = 0 by norm_num,
      Entry_1_6_6.psi_eq_gaussProduct 0
        (by norm_num [Entry_1_6_6.chapterDomain]),
      ramanujanTheta_right_zero]
    simp [qPochhammerInfinity, qPochhammerFactor]
  · have hsource := sourceTransformation q hq hq0
    have haux := Entry_1_7_8.evenDenominatorIdentity q hq
    have hbridge := final_product_bridge q hq hq0
    have heuler0 := eulerPochhammerInfinity_ne_zero q hq
    have hcross :
        leftSeries q * ramanujanTheta q (q ^ 7) =
          Entry_1_6_6.psi (q ^ 4) := by
      apply mul_left_cancel₀ heuler0
      calc
        qPochhammerInfinity q q *
              (leftSeries q * ramanujanTheta q (q ^ 7)) =
            qPochhammerInfinity q (q ^ 2) ^ 2 *
              (qPochhammerInfinity q q *
                Entry_1_7_8.evenDenominatorSeries q) *
                  ramanujanTheta q (q ^ 7) := by
          rw [hsource]
          ring
        _ = qPochhammerInfinity q (q ^ 2) ^ 2 *
              ramanujanTheta (q ^ 3) (q ^ 5) *
                ramanujanTheta q (q ^ 7) := by rw [haux]
        _ = qPochhammerInfinity q q * Entry_1_6_6.psi (q ^ 4) :=
          hbridge
    rw [statement]
    exact (eq_div_iff (theta17_ne_zero q hq)).2 hcross

end RNotes.PartII.Chapter01.Entry_1_7_11


