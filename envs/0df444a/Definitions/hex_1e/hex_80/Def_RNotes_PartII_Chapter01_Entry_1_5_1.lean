-- Prove2me | Definitions.hex_1e.hex_80.Def_RNotes_PartII_Chapter01_Entry_1_5_1
-- name    : RNotes_PartII_Chapter01_Entry_1_5_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:54:55.564635+00:00
-- url     : https://prove2.me/theorems/1e80e1de-065c-507f-bcf1-cfc876252c99
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_5_1
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_5_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 59 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_5_1 of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_PartII_Chapter01_Entry_1_4_18
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.5.1

Andrews--Berndt, Part II, Entry 1.5.1, printed page 23 (one-based chapter
PDF page 19), states, for arbitrary complex `a`,

    ∑ n≥0 a^n q^(n²)/(q;q)_n
      = (-a*q²;q²)∞ ∑ n≥0 a^n q^(n²)
          / ((q²;q²)_n (-a*q²;q²)_n)
      = (-a*q;q²)∞ ∑ n≥0 a^n q^(n²+n)
          / ((q²;q²)_n (-a*q;q²)_n).

The two right-hand quotient series can have zero finite denominators for
parameters allowed by the source.  We therefore cancel those denominators
against their outside products and prove the resulting everywhere-defined
continuations.  Both continued expressions are evaluated by the common
absolutely summable double series displayed in the book.  Regrouping that
double series by total degree uses Gauss's finite identity

    ∑_{m=0}^k q^m [k choose m]_(q²) = ∏_{j=1}^k (1+q^j).

On the regular locus, finite-prefix factorization recovers both quotient
expressions exactly.
-/

namespace RNotes.PartII.Chapter01.Entry_1_5_1

open RNotes
open scoped BigOperators

/-! ## Gauss's finite convolution identity -/

/-- The Gaussian polynomial sum occurring after a double series is grouped
by total degree. -/
noncomputable def gaussFiniteSum (q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    q ^ k * RNotes.Upstream.gaussianBinomial (q ^ 2) n k

/-- The defining Pascal recurrence, exposed through the audited facade. -/
theorem gaussianBinomial_succ_succ (q : ℂ) (n k : ℕ) :
    RNotes.Upstream.gaussianBinomial q (n + 1) (k + 1) =
      RNotes.Upstream.gaussianBinomial q n (k + 1) +
        q ^ (n - k) * RNotes.Upstream.gaussianBinomial q n k := by
  rfl

/-- The first Pascal contribution, together with the zero-index term, is
the preceding Gaussian sum. -/
theorem one_add_shifted_gaussian_sum (q : ℂ) (n : ℕ) :
    1 + ∑ k ∈ Finset.range (n + 1),
        q ^ (k + 1) *
          RNotes.Upstream.gaussianBinomial (q ^ 2) n (k + 1) =
      gaussFiniteSum q n := by
  let f : ℕ → ℂ := fun k =>
    q ^ k * RNotes.Upstream.gaussianBinomial (q ^ 2) n k
  calc
    1 + ∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) *
            RNotes.Upstream.gaussianBinomial (q ^ 2) n (k + 1) =
        1 + ∑ k ∈ Finset.range n, f (k + 1) := by
      rw [Finset.sum_range_succ]
      simp [f,
        RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt]
    _ = ∑ k ∈ Finset.range (n + 1), f k := by
      rw [Finset.sum_range_succ']
      simp [f]
      ring
    _ = gaussFiniteSum q n := by rfl

/-- Reflection of the lower Gaussian index evaluates the second Pascal
contribution. -/
theorem reflected_gaussian_sum (q : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ (k + 1) * (q ^ 2) ^ (n - k) *
          RNotes.Upstream.gaussianBinomial (q ^ 2) n k) =
      q ^ (n + 1) * gaussFiniteSum q n := by
  let f : ℕ → ℂ := fun k =>
    q ^ (k + 1) * (q ^ 2) ^ (n - k) *
      RNotes.Upstream.gaussianBinomial (q ^ 2) n k
  calc
    (∑ k ∈ Finset.range (n + 1),
        q ^ (k + 1) * (q ^ 2) ^ (n - k) *
          RNotes.Upstream.gaussianBinomial (q ^ 2) n k) =
        ∑ k ∈ Finset.range (n + 1), f (n - k) := by
      simpa [f] using (Finset.sum_range_reflect f (n + 1)).symm
    _ = ∑ k ∈ Finset.range (n + 1),
          q ^ (n + 1) *
            (q ^ k * RNotes.Upstream.gaussianBinomial (q ^ 2) n k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by
        simpa using (Finset.mem_range.mp hk)
      have hsymm :=
        (RNotes.Upstream.gaussianBinomial_symm (q ^ 2) n k hkn).symm
      simp only [f, Nat.sub_sub_self hkn]
      rw [hsymm]
      have hpow :
          q ^ (n - k + 1) * (q ^ 2) ^ k =
            q ^ (n + 1) * q ^ k := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    _ = q ^ (n + 1) * gaussFiniteSum q n := by
      rw [gaussFiniteSum, Finset.mul_sum]

/-- Gauss's finite sum satisfies the same first-order recurrence as
`∏_{j=1}^n (1+q^j)`. -/
theorem gaussFiniteSum_succ (q : ℂ) (n : ℕ) :
    gaussFiniteSum q (n + 1) =
      (1 + q ^ (n + 1)) * gaussFiniteSum q n := by
  have hfirst := one_add_shifted_gaussian_sum q n
  have hsecond := reflected_gaussian_sum q n
  calc
    gaussFiniteSum q (n + 1) =
        1 + ∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) *
            RNotes.Upstream.gaussianBinomial (q ^ 2) (n + 1) (k + 1) := by
      rw [gaussFiniteSum, Finset.sum_range_succ']
      simp
      ring
    _ = (1 + ∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) *
            RNotes.Upstream.gaussianBinomial (q ^ 2) n (k + 1)) +
        ∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) * (q ^ 2) ^ (n - k) *
            RNotes.Upstream.gaussianBinomial (q ^ 2) n k := by
      simp_rw [gaussianBinomial_succ_succ, mul_add, mul_assoc]
      rw [Finset.sum_add_distrib]
      ring
    _ = gaussFiniteSum q n +
          q ^ (n + 1) * gaussFiniteSum q n := by
      rw [hfirst, hsecond]
    _ = (1 + q ^ (n + 1)) * gaussFiniteSum q n := by ring

/-- Gauss's finite identity in q-Pochhammer form. -/
theorem gaussFiniteSum_eq_finiteProduct (q : ℂ) (n : ℕ) :
    gaussFiniteSum q n =
      RNotes.Upstream.finiteQPoch (-q) q n := by
  induction n with
  | zero =>
      simp [gaussFiniteSum, RNotes.Upstream.finiteQPoch]
  | succ n ih =>
      rw [gaussFiniteSum_succ,
        RNotes.Upstream.finiteQPoch_succ, ih]
      rw [pow_succ]
      ring

/-! ## Source and corrected formulations -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Regularity of the finite denominators in the first right-hand series. -/
def FirstDenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0

/-- Regularity of the finite denominators in the second right-hand series. -/
def SecondDenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    RNotes.Upstream.finiteQPoch (-a * q) (q ^ 2) n ≠ 0

/-- The left summand in Entry 1.5.1. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch q q n

/-- The left series. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The summand in the first right-hand quotient series. -/
noncomputable def firstLiteralTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)

/-- The first right-hand quotient series. -/
noncomputable def firstLiteralSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstLiteralTerm a q n

/-- The summand in the second right-hand quotient series. -/
noncomputable def secondLiteralTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2 + n) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (-a * q) (q ^ 2) n)

/-- The second right-hand quotient series. -/
noncomputable def secondLiteralSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, secondLiteralTerm a q n

/-- The two equalities exactly as displayed by the source. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  leftSeries a q =
      qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
        firstLiteralSeries a q ∧
    qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
        firstLiteralSeries a q =
      qPochhammerInfinity (-a * q) (q ^ 2) *
        secondLiteralSeries a q

/-- Cancelling the first finite denominator against its outside product
leaves this shifted product tail. -/
noncomputable def extendedFirstTerm (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity
      (-a * q ^ 2 * (q ^ 2) ^ n) (q ^ 2) *
    a ^ n * q ^ (n ^ 2) /
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The denominator-free first right-hand expression. -/
noncomputable def extendedFirstSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, extendedFirstTerm a q n

/-- The analogous continuation of the second right-hand expression. -/
noncomputable def extendedSecondTerm (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity
      (-a * q * (q ^ 2) ^ n) (q ^ 2) *
    a ^ n * q ^ (n ^ 2 + n) /
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The denominator-free second right-hand expression. -/
noncomputable def extendedSecondSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, extendedSecondTerm a q n

/-- The analytic identity after both removable denominator families are
cancelled. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  leftSeries a q = extendedFirstSeries a q ∧
    extendedFirstSeries a q = extendedSecondSeries a q

/-! ## Source-domain failure -/

/-- The source permits a zero finite denominator.  At `q=1/2` and `a=-4`,
the first factor of `(-a*q²;q²)_1` is zero. -/
theorem chapterDomain_not_firstDenominatorAdmissible :
    ∃ a q : ℂ,
      chapterDomain q ∧ ¬ FirstDenominatorAdmissible a q := by
  refine ⟨-4, (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [chapterDomain, Complex.norm_real]
  · intro hden
    have hbad := hden 1
    norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## Finite convolution -/

/-- Squaring every finite Euler factor splits it into its positive and
negative base-`q` factors. -/
theorem finiteEulerSquare_split (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n =
      RNotes.Upstream.finiteQPoch q q n *
        RNotes.Upstream.finiteQPoch (-q) q n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ, ih]
      rw [← pow_mul, pow_succ]
      ring

/-- The finite convolution left after total-degree regrouping. -/
noncomputable def finiteConvolution (q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    q ^ k /
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) k *
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - k))

/-- A convolution summand is a Gaussian coefficient divided by the common
finite Euler product. -/
theorem finiteConvolutionTerm_eq_gaussian (q : ℂ) (n k : ℕ)
    (hq : chapterDomain q) (hk : k ≤ n) :
    q ^ k /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) k *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - k)) =
      q ^ k * RNotes.Upstream.gaussianBinomial (q ^ 2) n k /
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hkden := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 k
  have hrest := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 (n - k)
  have hnden := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hgauss := RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer
    (q ^ 2) n k hk
  have hgauss' :
    RNotes.Upstream.gaussianBinomial (q ^ 2) n k *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) k *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - k) =
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hgauss
  field_simp [hkden, hrest, hnden]
  linear_combination -q ^ k * hgauss'

/-- Gauss's finite identity evaluates the convolution by a single base-`q`
Euler denominator. -/
theorem finiteConvolution_eq (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    finiteConvolution q n =
      1 / RNotes.Upstream.finiteQPoch q q n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hQden := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hqden := finiteEulerPochhammer_ne_zero q hq n
  have hneg : RNotes.Upstream.finiteQPoch (-q) q n ≠ 0 := by
    intro hz
    have hsplit := finiteEulerSquare_split q n
    rw [hz, mul_zero] at hsplit
    exact hQden hsplit
  calc
    finiteConvolution q n =
        gaussFiniteSum q n /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [finiteConvolution, gaussFiniteSum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      exact finiteConvolutionTerm_eq_gaussian q n k hq
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = RNotes.Upstream.finiteQPoch (-q) q n /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [gaussFiniteSum_eq_finiteProduct]
    _ = 1 / RNotes.Upstream.finiteQPoch q q n := by
      rw [finiteEulerSquare_split]
      field_simp [hqden, hneg]

/-! ## The common double series -/

/-- The quadratically decaying coefficient on the first axis. -/
noncomputable def squareTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The common double-series kernel printed in the source. -/
noncomputable def doubleTerm (a q : ℂ) (n m : ℕ) : ℂ :=
  squareTerm a q n *
    Entry_1_4_6.eulerParameterTerm (q ^ 2) a m *
      (q ^ 2) ^ (n * m)

/-- The first-axis square series is absolutely summable. -/
theorem squareTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (squareTerm a q) := by
  have h := Entry_1_4_8.leftSeries_summable 0 a q hq
  exact h.congr fun n => by
    unfold squareTerm Entry_1_4_8.leftTerm
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]

/-- The common double series is absolutely summable for every complex
parameter `a`. -/
theorem doubleTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm a q)) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hsquare := squareTerm_summable a q hq
  have heuler :=
    Entry_1_4_8.eulerParameterSeries_summable (q ^ 2) a hq2
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖squareTerm a q p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm (q ^ 2) a p.2‖) :=
    hsquare.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  rw [Function.uncurry_apply_pair, doubleTerm,
    norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (squareTerm a q n))
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm (q ^ 2) a m))))

/-! ### Row and column evaluations -/

/-- Moving the cross power into Euler's parameter identifies a row. -/
theorem doubleTerm_eq_firstRowTerm (a q : ℂ) (n m : ℕ) :
    doubleTerm a q n m =
      squareTerm a q n *
        Entry_1_4_6.eulerParameterTerm
          (q ^ 2) (a * (q ^ 2) ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Euler's product formula evaluates a row as the shifted product in the
first continued expression. -/
theorem firstRow_eq (a q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    (∑' m : ℕ, doubleTerm a q n m) =
      squareTerm a q n *
        qPochhammerInfinity
          (-a * q ^ 2 * (q ^ 2) ^ n) (q ^ 2) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  calc
    (∑' m : ℕ, doubleTerm a q n m) =
        ∑' m : ℕ, squareTerm a q n *
          Entry_1_4_6.eulerParameterTerm
            (q ^ 2) (a * (q ^ 2) ^ n) m :=
      tsum_congr (doubleTerm_eq_firstRowTerm a q n)
    _ = squareTerm a q n *
          Entry_1_4_6.eulerParameterSeries
            (q ^ 2) (a * (q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = squareTerm a q n *
          qPochhammerInfinity
            (-(a * (q ^ 2) ^ n) * (q ^ 2)) (q ^ 2) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) (a * (q ^ 2) ^ n) hq2]
    _ = squareTerm a q n *
          qPochhammerInfinity
            (-a * q ^ 2 * (q ^ 2) ^ n) (q ^ 2) := by
      congr 2
      ring

/-- A row is the corresponding term of the first continued expression. -/
theorem extendedFirstTerm_eq_row (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    extendedFirstTerm a q n =
      ∑' m : ℕ, doubleTerm a q n m := by
  rw [firstRow_eq a q n hq]
  unfold extendedFirstTerm squareTerm
  ring

/-- With `q≠0`, a column is Euler's series with parameter
`(a/q)*(q²)^n`. -/
theorem doubleTerm_eq_secondColumnTerm (a q : ℂ) (n m : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    doubleTerm a q m n =
      (a ^ n * q ^ (n ^ 2 + n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) *
        Entry_1_4_6.eulerParameterTerm
          (q ^ 2) ((a / q) * (q ^ 2) ^ n) m := by
  unfold doubleTerm squareTerm Entry_1_4_6.eulerParameterTerm
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hdenn := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hdenm := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 m
  have htri (r : ℕ) :
      (q ^ 2) ^ RNotesQseries.triangular r =
        q ^ (r ^ 2 + r) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
    congr 1
    ring
  have hcross :
      (q ^ 2) ^ (m * n) = q ^ (2 * (m * n)) := by
    rw [← pow_mul]
  have hshift :
      ((q ^ 2) ^ n) ^ m = q ^ (2 * n * m) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [htri n, htri m, hcross]
  rw [show (a / q) * (q ^ 2) ^ n =
      (a * (q ^ 2) ^ n) / q by field_simp [hq0]]
  rw [div_pow, mul_pow, hshift]
  field_simp [hq0, hdenn, hdenm]
  ring_nf

/-- Euler evaluates a column as the shifted product in the second continued
expression. -/
theorem secondColumn_eq (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑' m : ℕ, doubleTerm a q m n) =
      (a ^ n * q ^ (n ^ 2 + n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) *
        qPochhammerInfinity
          (-a * q * (q ^ 2) ^ n) (q ^ 2) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  calc
    (∑' m : ℕ, doubleTerm a q m n) =
        ∑' m : ℕ,
          (a ^ n * q ^ (n ^ 2 + n) /
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) *
            Entry_1_4_6.eulerParameterTerm
              (q ^ 2) ((a / q) * (q ^ 2) ^ n) m :=
      tsum_congr fun m =>
        doubleTerm_eq_secondColumnTerm a q n m hq hq0
    _ = (a ^ n * q ^ (n ^ 2 + n) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) *
          Entry_1_4_6.eulerParameterSeries
            (q ^ 2) ((a / q) * (q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = (a ^ n * q ^ (n ^ 2 + n) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) *
          qPochhammerInfinity
            (-((a / q) * (q ^ 2) ^ n) * (q ^ 2)) (q ^ 2) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) ((a / q) * (q ^ 2) ^ n) hq2]
    _ = (a ^ n * q ^ (n ^ 2 + n) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) *
          qPochhammerInfinity
            (-a * q * (q ^ 2) ^ n) (q ^ 2) := by
      congr 2
      field_simp [hq0]

/-- A column is the corresponding term of the second continued expression. -/
theorem extendedSecondTerm_eq_column (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    extendedSecondTerm a q n =
      ∑' m : ℕ, doubleTerm a q m n := by
  rw [secondColumn_eq a q n hq hq0]
  unfold extendedSecondTerm
  ring

/-! ### Total-degree regrouping -/

/-- On one antidiagonal, the double kernel separates into the left monomial
and a finite convolution coefficient. -/
theorem doubleTerm_totalDegree (a q : ℂ) (n m k : ℕ)
    (hq : chapterDomain q) (hdegree : n + m = k) :
    doubleTerm a q n m =
      a ^ k * q ^ (k ^ 2) *
        (q ^ m /
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m)) := by
  subst k
  unfold doubleTerm squareTerm Entry_1_4_6.eulerParameterTerm
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hdenn := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hdenm := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 m
  have htri :
      (q ^ 2) ^ RNotesQseries.triangular m =
        q ^ (m ^ 2 + m) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
    congr 1
    ring
  have hcross :
      (q ^ 2) ^ (n * m) = q ^ (2 * (n * m)) := by
    rw [← pow_mul]
  rw [htri, hcross]
  field_simp [hdenn, hdenm]
  ring_nf

/-- The sum on one antidiagonal is exactly one left summand. -/
theorem antidiagonalSum_eq_leftTerm (a q : ℂ) (k : ℕ)
    (hq : chapterDomain q) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a q p.1 p.2) =
      leftTerm a q k := by
  have hreflect :
      (∑ n ∈ Finset.range (k + 1),
          q ^ (k - n) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))) =
        finiteConvolution q k := by
    let f : ℕ → ℂ := fun n =>
      q ^ n /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))
    calc
      (∑ n ∈ Finset.range (k + 1),
          q ^ (k - n) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))) =
          ∑ n ∈ Finset.range (k + 1), f (k - n) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnk : n ≤ k :=
          Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        simp only [f, Nat.sub_sub_self hnk]
        rw [mul_comm]
      _ = ∑ n ∈ Finset.range (k + 1), f n := by
        simpa using Finset.sum_range_reflect f (k + 1)
      _ = finiteConvolution q k := by rfl
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a q p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          a ^ k * q ^ (k ^ 2) *
            (q ^ p.2 /
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.1 *
                RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.2)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact doubleTerm_totalDegree a q p.1 p.2 k hq
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    _ = a ^ k * q ^ (k ^ 2) *
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            q ^ p.2 /
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.1 *
                RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.2)) := by
      rw [Finset.mul_sum]
    _ = a ^ k * q ^ (k ^ 2) * finiteConvolution q k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        hreflect]
    _ = leftTerm a q k := by
      rw [finiteConvolution_eq q k hq]
      unfold leftTerm
      ring

/-- Regrouping the absolutely summable double series by antidiagonals gives
the source's left series. -/
theorem doubleSeries_eq_leftSeries (a q : ℂ) (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) =
      leftSeries a q := by
  have hdouble := doubleTerm_summable a q hq
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      doubleTerm a q (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) := by
    exact e.summable_iff.mpr hdouble
  calc
    (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) =
        ∑' x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a q (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2 := by
      exact (e.tsum_eq (fun p : ℕ × ℕ => doubleTerm a q p.1 p.2)).symm
    _ = ∑' k : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a q (p : ℕ × ℕ).1 (p : ℕ × ℕ).2 := by
      exact hsigma.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a q p.1 p.2 := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
        (fun p : ℕ × ℕ => doubleTerm a q p.1 p.2)
    _ = ∑' k : ℕ, leftTerm a q k := by
      exact tsum_congr fun k => antidiagonalSum_eq_leftTerm a q k hq
    _ = leftSeries a q := by rfl

/-! ## Assembly of the corrected identity -/

/-- Every positive-index left summand vanishes at the zero base. -/
theorem leftTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    leftTerm a 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- Every positive-index first continued summand vanishes at the zero base. -/
theorem extendedFirstTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    extendedFirstTerm a 0 (n + 1) = 0 := by
  simp [extendedFirstTerm]

/-- Every positive-index second continued summand vanishes at the zero base. -/
theorem extendedSecondTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    extendedSecondTerm a 0 (n + 1) = 0 := by
  simp [extendedSecondTerm]

/-- The left series has value one at the zero base. -/
@[simp] theorem leftSeries_q_zero (a : ℂ) :
    leftSeries a 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a n

/-- The first continued series has value one at the zero base. -/
@[simp] theorem extendedFirstSeries_q_zero (a : ℂ) :
    extendedFirstSeries a 0 = 1 := by
  rw [extendedFirstSeries, tsum_eq_single 0]
  · simp [extendedFirstTerm, qPochhammerInfinity, qPochhammerFactor]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact extendedFirstTerm_q_zero_succ a n

/-- The second continued series has value one at the zero base. -/
@[simp] theorem extendedSecondSeries_q_zero (a : ℂ) :
    extendedSecondSeries a 0 = 1 := by
  rw [extendedSecondSeries, tsum_eq_single 0]
  · simp [extendedSecondTerm, qPochhammerInfinity, qPochhammerFactor]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact extendedSecondTerm_q_zero_succ a n

/-- Both summation orders of the source's common double series prove the
denominator-free version of Entry 1.5.1. -/
theorem correctedIdentity (a q : ℂ) (hq : chapterDomain q) :
    correctedStatement a q := by
  by_cases hq0 : q = 0
  · subst q
    simp [correctedStatement]
  · have hdouble := doubleTerm_summable a q hq
    have hiter :
        HasSum (fun n : ℕ => ∑' m : ℕ, doubleTerm a q n m)
          (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) := by
      exact hdouble.hasSum.prod_fiberwise fun n =>
        (hdouble.prod_factor n).hasSum
    rw [correctedStatement, extendedFirstSeries, extendedSecondSeries]
    constructor
    · calc
        leftSeries a q =
            ∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2 :=
          (doubleSeries_eq_leftSeries a q hq).symm
        _ = ∑' n : ℕ, ∑' m : ℕ, doubleTerm a q n m :=
          hiter.tsum_eq.symm
        _ = ∑' n : ℕ, extendedFirstTerm a q n := by
          exact tsum_congr fun n =>
            (extendedFirstTerm_eq_row a q n hq).symm
    · calc
        (∑' n : ℕ, extendedFirstTerm a q n) =
            ∑' n : ℕ, ∑' m : ℕ, doubleTerm a q n m := by
          exact tsum_congr fun n => extendedFirstTerm_eq_row a q n hq
        _ = ∑' n : ℕ, ∑' m : ℕ, doubleTerm a q m n := by
          rw [hdouble.tsum_comm]
        _ = ∑' n : ℕ, extendedSecondTerm a q n := by
          exact tsum_congr fun n =>
            (extendedSecondTerm_eq_column a q n hq hq0).symm

/-! ## Bridges back to the printed quotients -/

/-- The first outside product cancels every regular finite denominator. -/
theorem firstProduct_mul_literalSeries (a q : ℂ)
    (hq : chapterDomain q) (hden : FirstDenominatorAdmissible a q) :
    qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
        firstLiteralSeries a q =
      extendedFirstSeries a q := by
  rw [firstLiteralSeries, extendedFirstSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q ^ 2) (q ^ 2) hq2 n
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hdenn :
      RNotes.Upstream.finiteQPoch (-(a * q ^ 2)) (q ^ 2) n ≠ 0 := by
    convert hden n using 1 <;> (try rfl)
    ring_nf
  rw [hsplit]
  unfold firstLiteralTerm extendedFirstTerm
  field_simp [hdenn, hEuler]

/-- The second outside product cancels every regular finite denominator. -/
theorem secondProduct_mul_literalSeries (a q : ℂ)
    (hq : chapterDomain q) (hden : SecondDenominatorAdmissible a q) :
    qPochhammerInfinity (-a * q) (q ^ 2) *
        secondLiteralSeries a q =
      extendedSecondSeries a q := by
  rw [secondLiteralSeries, extendedSecondSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q) (q ^ 2) hq2 n
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hdenn :
      RNotes.Upstream.finiteQPoch (-(a * q)) (q ^ 2) n ≠ 0 := by
    convert hden n using 1 <;> (try rfl)
    ring_nf
  rw [hsplit]
  unfold secondLiteralTerm extendedSecondTerm
  field_simp [hdenn, hEuler]

/-- On the regular locus, the corrected identity is exactly the two
quotient-series equalities printed in Entry 1.5.1. -/
theorem regularLocusIdentity (a q : ℂ)
    (hq : chapterDomain q)
    (hfirst : FirstDenominatorAdmissible a q)
    (hsecond : SecondDenominatorAdmissible a q) :
    literalStatement a q := by
  have hcorrected := correctedIdentity a q hq
  rw [correctedStatement] at hcorrected
  rw [literalStatement,
    firstProduct_mul_literalSeries a q hq hfirst,
    secondProduct_mul_literalSeries a q hq hsecond]
  exact hcorrected

/-- The two finite-prefix cancellations state the exact relation between the
source's displayed expressions and their denominator-free continuations. -/
theorem relationToSource (a q : ℂ)
    (hq : chapterDomain q)
    (hfirst : FirstDenominatorAdmissible a q)
    (hsecond : SecondDenominatorAdmissible a q) :
    qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
          firstLiteralSeries a q = extendedFirstSeries a q ∧
      qPochhammerInfinity (-a * q) (q ^ 2) *
          secondLiteralSeries a q = extendedSecondSeries a q :=
  ⟨firstProduct_mul_literalSeries a q hq hfirst,
    secondProduct_mul_literalSeries a q hq hsecond⟩

/-! ## Somos's symmetric form -/

/-- The denominator-free continuation of the function `F(a,b;q)` introduced
immediately after Entry 1.5.1. -/
noncomputable def somosTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-b * q * (q ^ 2) ^ n) (q ^ 2) *
    a ^ n * q ^ (n ^ 2) /
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The continued Somos function. -/
noncomputable def somosSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, somosTerm a b q n

/-- Somos's observation `(1.5.1)` in denominator-free form. -/
noncomputable def somosStatement (a b q : ℂ) : Prop :=
  somosSeries a b q = somosSeries b a q

/-- Away from the zero base, the continued Somos summand is exactly the
`h=1`, base-`q²` specialization of Entry 1.4.17. -/
theorem entry17Term_eq_somosTerm (a b q : ℂ) (n : ℕ)
    (hq0 : q ≠ 0) :
    Entry_1_4_17.continuedTerm
        (b / q) (a / q) (q ^ 2) 1 n =
      somosTerm a b q n := by
  have hparam :
      -(b / q) * (q ^ 2) ^ (1 * n + 1) =
        -b * q * (q ^ 2) ^ n := by
    rw [show 1 * n + 1 = n + 1 by omega, pow_succ]
    field_simp [hq0]
  have htri :
      (q ^ 2) ^ RNotesQseries.triangular n =
        q ^ (n ^ 2 + n) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
    congr 1
    ring
  have hcoeff :
      (a / q) ^ n *
          (q ^ 2) ^ RNotesQseries.triangular n =
        a ^ n * q ^ (n ^ 2) := by
    rw [div_pow, htri]
    field_simp [hq0]
    ring_nf
  unfold Entry_1_4_17.continuedTerm somosTerm
  rw [hparam]
  calc
    qPochhammerInfinity (-b * q * (q ^ 2) ^ n) (q ^ 2) *
          (a / q) ^ n *
          (q ^ 2) ^ RNotesQseries.triangular n /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n =
        (qPochhammerInfinity (-b * q * (q ^ 2) ^ n) (q ^ 2) *
          ((a / q) ^ n *
            (q ^ 2) ^ RNotesQseries.triangular n)) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by ring
    _ = (qPochhammerInfinity (-b * q * (q ^ 2) ^ n) (q ^ 2) *
          (a ^ n * q ^ (n ^ 2))) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [hcoeff]
    _ = qPochhammerInfinity (-b * q * (q ^ 2) ^ n) (q ^ 2) *
          a ^ n * q ^ (n ^ 2) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by ring

/-- The corresponding whole series are identical. -/
theorem entry17Series_eq_somosSeries (a b q : ℂ)
    (hq0 : q ≠ 0) :
    Entry_1_4_17.continuedSeries
        (b / q) (a / q) (q ^ 2) 1 =
      somosSeries a b q := by
  rw [Entry_1_4_17.continuedSeries, somosSeries]
  exact tsum_congr fun n => entry17Term_eq_somosTerm a b q n hq0

/-- Every positive-index Somos summand vanishes at the zero base. -/
theorem somosTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    somosTerm a b 0 (n + 1) = 0 := by
  simp [somosTerm]

/-- The continued Somos function has value one at the zero base. -/
@[simp] theorem somosSeries_q_zero (a b : ℂ) :
    somosSeries a b 0 = 1 := by
  rw [somosSeries, tsum_eq_single 0]
  · simp [somosTerm, qPochhammerInfinity, qPochhammerFactor]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact somosTerm_q_zero_succ a b n

/-- Somos's two-parameter symmetry follows from Entry 1.4.17 at `h=1` and
base `q²`; the zero base is handled directly. -/
theorem somosSymmetry (a b q : ℂ) (hq : chapterDomain q) :
    somosStatement a b q := by
  by_cases hq0 : q = 0
  · subst q
    simp [somosStatement]
  · have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
    have hsymm := Entry_1_4_17.correctedSymmetry
      (b / q) (a / q) (q ^ 2) 1 ⟨by omega, hq2⟩
    rw [Entry_1_4_17.correctedStatement,
      entry17Series_eq_somosSeries a b q hq0,
      entry17Series_eq_somosSeries b a q hq0] at hsymm
    exact hsymm

/-- The two continued right-hand expressions in Entry 1.5.1 are the
specializations `F(a,a*q;q)` and `F(a*q,a;q)`. -/
theorem rightExpressions_eq_somosSpecializations (a q : ℂ) :
    extendedFirstSeries a q = somosSeries a (a * q) q ∧
      extendedSecondSeries a q = somosSeries (a * q) a q := by
  constructor
  · rw [extendedFirstSeries, somosSeries]
    apply tsum_congr
    intro n
    unfold extendedFirstTerm somosTerm
    ring_nf
  · rw [extendedSecondSeries, somosSeries]
    apply tsum_congr
    intro n
    unfold extendedSecondTerm somosTerm
    rw [mul_pow]
    have hpower : q ^ (n ^ 2 + n) = q ^ n * q ^ (n ^ 2) := by
      rw [show n ^ 2 + n = n + n ^ 2 by omega, pow_add]
    rw [hpower]
    ring

end RNotes.PartII.Chapter01.Entry_1_5_1


