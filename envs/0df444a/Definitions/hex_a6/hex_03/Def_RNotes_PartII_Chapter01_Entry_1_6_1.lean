-- Prove2me | Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
-- name    : RNotes_PartII_Chapter01_Entry_1_6_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:02:48.957461+00:00
-- url     : https://prove2.me/theorems/a603cb20-acbc-5f74-aaa0-a529733d7893
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_6_1
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_6_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 45 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_6_1 of the rnote repository at 163a232e.

import Definitions.hex_c8.hex_b2.Def_RNotes_PartII_Chapter01_Entry_1_5_4
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.6.1

Andrews--Berndt, Part II, Entry 1.6.1, printed page 24 (one-based chapter
PDF page 20), states, for arbitrary complex `a` and `b`,

    (a*q;q)∞ ∑ n≥0 b^n q^(n²) / ((q;q)_n (a*q;q)_n)
      = ∑ n≥0 (-1)^n (b/a;q)_n a^n q^(n(n+1)/2) / (q;q)_n.

The printed domain has two removable defects: `b/a` is undefined in the
ordinary mathematical notation at `a=0`, and `(a*q;q)_n` can vanish.  We
replace `a^n (b/a;q)_n` by the homogeneous finite product
`∏_{j<n}(a-b*q^j)` and cancel the left finite denominator against the
outside infinite product.

The proof is elementary.  Expanding the resulting shifted product produces
an absolutely summable double series.  On total degree `k`, its finite
coefficient is exactly the homogeneous finite q-binomial theorem for
`∏_{j<k}(a-b*q^j)`.  This gives a denominator-free theorem for every
complex `a,b`, without reproducing the source's two parameters tending to
infinity.
-/

namespace RNotes.PartII.Chapter01.Entry_1_6_1

open RNotes
open scoped BigOperators

/-! ## The homogeneous finite q-binomial identity -/

/-- The backward triangular exponent `n(n-1)/2`. -/
def backwardTriangular (n : ℕ) : ℕ :=
  n * (n - 1) / 2

/-- The backward and forward triangular exponents differ by `n`. -/
theorem backwardTriangular_add (n : ℕ) :
    backwardTriangular n + n = RNotesQseries.triangular n := by
  cases n with
  | zero => simp [backwardTriangular]
  | succ n =>
      simpa [backwardTriangular, RNotesQseries.triangular,
        Nat.mul_comm] using
        (RNotesQseries.triangular_succ n).symm

/-- The homogeneous polynomial continuation of
`a^n (b/a;q)_n`, defined at `a=0` as well. -/
noncomputable def affinePochhammer (a b q : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (a - b * q ^ j)

/-- Appending the last factor of the homogeneous product. -/
theorem affinePochhammer_succ (a b q : ℂ) (n : ℕ) :
    affinePochhammer a b q (n + 1) =
      affinePochhammer a b q n * (a - b * q ^ n) := by
  simp [affinePochhammer, Finset.prod_range_succ]

/-- Away from `a=0`, the homogeneous product is the source's finite
q-Pochhammer factor multiplied by `a^n`. -/
theorem affinePochhammer_eq_scaled (a b q : ℂ) (n : ℕ)
    (ha : a ≠ 0) :
    affinePochhammer a b q n =
      a ^ n * RNotes.Upstream.finiteQPoch (b / a) q n := by
  induction n with
  | zero => simp [affinePochhammer]
  | succ n ih =>
      rw [affinePochhammer_succ,
        RNotes.Upstream.finiteQPoch_succ, ih, pow_succ]
      field_simp [ha]

/-- The homogeneous Gaussian sum which appears on an antidiagonal of the
double series. -/
noncomputable def affineGaussianSum (a b q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    RNotes.Upstream.gaussianBinomial q n k *
      q ^ backwardTriangular k * (-1 : ℂ) ^ k *
        b ^ k * a ^ (n - k)

/-- When `a` is nonzero, homogenizing the audited finite q-binomial theorem
evaluates the Gaussian sum. -/
theorem affineGaussianSum_eq_of_ne_zero (a b q : ℂ) (n : ℕ)
    (ha : a ≠ 0) :
    affineGaussianSum a b q n = affinePochhammer a b q n := by
  have hbin := RNotes.Upstream.finiteQPoch_qBinomialExpansion
    q (b / a) n
  rw [affinePochhammer_eq_scaled a b q n ha, hbin,
    Finset.mul_sum]
  unfold affineGaussianSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hpow : a ^ n * (b / a) ^ k = b ^ k * a ^ (n - k) := by
    rw [show n = (n - k) + k by omega, pow_add, div_pow]
    field_simp [pow_ne_zero k ha]
    rw [Nat.sub_add_cancel hkn]
    ring
  rw [show backwardTriangular k = k * (k - 1) / 2 by rfl]
  calc
    RNotes.Upstream.gaussianBinomial q n k *
          q ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ k *
            b ^ k * a ^ (n - k) =
        RNotes.Upstream.gaussianBinomial q n k *
          q ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ k *
            (a ^ n * (b / a) ^ k) := by rw [hpow]; ring
    _ = a ^ n *
        (RNotes.Upstream.gaussianBinomial q n k *
          q ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ k *
            (b / a) ^ k) := by ring

/-- At `a=0`, the homogeneous product has one explicit monomial. -/
theorem affinePochhammer_zero (b q : ℂ) (n : ℕ) :
    affinePochhammer 0 b q n =
      (-1 : ℂ) ^ n * b ^ n * q ^ backwardTriangular n := by
  induction n with
  | zero => simp [affinePochhammer, backwardTriangular]
  | succ n ih =>
      rw [affinePochhammer_succ, ih, pow_succ, pow_succ]
      have hback : backwardTriangular (n + 1) =
          backwardTriangular n + n := by
        have hprev := backwardTriangular_add n
        have hnext := backwardTriangular_add (n + 1)
        have htri := RNotesQseries.triangular_succ n
        change RNotesQseries.triangular (n + 1) =
          RNotesQseries.triangular n + (n + 1) at htri
        omega
      rw [hback, pow_add]
      ring

/-- The finite identity also holds at the removable point `a=0`; all
Gaussian summands except the top one vanish. -/
theorem affineGaussianSum_zero (b q : ℂ) (n : ℕ) :
    affineGaussianSum 0 b q n = affinePochhammer 0 b q n := by
  rw [affineGaussianSum, Finset.sum_eq_single n]
  · rw [affinePochhammer_zero]
    simp
    ring
  · intro k hk hkn
    have hklt : k < n := by
      have hkle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      omega
    have hsub : n - k ≠ 0 := by omega
    simp [hsub]
  · simp

/-- Homogeneous finite q-binomial theorem, including the point `a=0`. -/
theorem affineGaussianSum_eq (a b q : ℂ) (n : ℕ) :
    affineGaussianSum a b q n = affinePochhammer a b q n := by
  by_cases ha : a = 0
  · subst a
    exact affineGaussianSum_zero b q n
  · exact affineGaussianSum_eq_of_ne_zero a b q n ha

/-! ## Source and corrected formulations -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Nonvanishing of the finite denominator family printed on the left. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch (a * q) q n ≠ 0

/-- Both restrictions needed to read the printed formula literally. -/
def LiteralAdmissible (a q : ℂ) : Prop :=
  a ≠ 0 ∧ DenominatorAdmissible a q

/-- The quotient summand printed on the left. -/
noncomputable def literalLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  b ^ n * q ^ (n ^ 2) /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (a * q) q n)

/-- The printed left series. -/
noncomputable def literalLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a b q n

/-- The summand printed on the right. -/
noncomputable def literalRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch (b / a) q n *
      a ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch q q n

/-- The printed right series. -/
noncomputable def literalRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a b q n

/-- Entry 1.6.1 in its literal quotient notation. -/
noncomputable def literalStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (a * q) q * literalLeftSeries a b q =
    literalRightSeries a b q

/-- Cancelling the finite left denominator leaves a shifted infinite-product
tail. -/
noncomputable def extendedLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity ((a * q) * q ^ n) q *
    (b ^ n * q ^ (n ^ 2) /
      RNotes.Upstream.finiteQPoch q q n)

/-- The denominator-free continuation of the printed left side. -/
noncomputable def extendedLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, extendedLeftTerm a b q n

/-- The polynomially continued right summand. -/
noncomputable def correctedRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * affinePochhammer a b q n *
      q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch q q n

/-- The polynomially continued right series. -/
noncomputable def correctedRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, correctedRightTerm a b q n

/-- The everywhere-defined corrected identity. -/
noncomputable def correctedStatement (a b q : ℂ) : Prop :=
  extendedLeftSeries a b q = correctedRightSeries a b q

/-! ## Defects in the printed unrestricted parameter domain -/

/-- The printed quantifier includes both the undefined ratio `b/a` at
`a=0` and parameters with a zero finite denominator. -/
theorem printedDomain_has_two_failures :
    (∃ a q : ℂ, chapterDomain q ∧ a = 0) ∧
      (∃ a q : ℂ, chapterDomain q ∧
        ¬ DenominatorAdmissible a q) := by
  constructor
  · exact ⟨0, 0, by norm_num [chapterDomain], rfl⟩
  · refine ⟨2, (1 / 2 : ℂ), ?_, ?_⟩
    · norm_num [chapterDomain, Complex.norm_real]
    · intro h
      have hbad := h 1
      norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## Absolute convergence and row evaluation -/

/-- The quadratically decaying coefficient on the first axis. -/
noncomputable def squareTerm (b q : ℂ) (n : ℕ) : ℂ :=
  b ^ n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch q q n

/-- The first-axis square series is absolutely summable for every complex
`b` in the open unit disk. -/
theorem squareTerm_summable (b q : ℂ) (hq : chapterDomain q) :
    Summable (squareTerm b q) := by
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
      (eulerPochhammerInfinity_ne_zero q hq)
  have hC0 : 0 ≤ C :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hC 0)
  have hmajor : Summable (fun n : ℕ =>
      C * (‖b‖ ^ n *
        ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular
      ‖b‖ q (norm_nonneg b) hq).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have htail := Entry_1_4_6.norm_sqPower_le_triangularPower q hq n
  rw [squareTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  calc
    ‖b‖ ^ n * ‖q ^ (n ^ 2)‖ *
          ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤
        ‖b‖ ^ n * ‖q ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (‖b‖ ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by ring

/-- The elementary double-series kernel: its rows expand the shifted product
on the corrected left side. -/
noncomputable def doubleTerm (a b q : ℂ) (n m : ℕ) : ℂ :=
  squareTerm b q n * Entry_1_4_6.eulerParameterTerm q (-a) m *
    q ^ (n * m)

/-- The double series is absolutely summable. -/
theorem doubleTerm_summable (a b q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm a b q)) := by
  have hsquare := squareTerm_summable b q hq
  have heuler := Entry_1_4_8.eulerParameterSeries_summable q (-a) hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖squareTerm b q p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm q (-a) p.2‖) :=
    hsquare.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [Function.uncurry_apply_pair, doubleTerm,
    norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (squareTerm b q n))
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm q (-a) m))))

/-- Moving the cross power into Euler's parameter identifies a row. -/
theorem doubleTerm_eq_rowTerm (a b q : ℂ) (n m : ℕ) :
    doubleTerm a b q n m =
      squareTerm b q n *
        Entry_1_4_6.eulerParameterTerm q ((-a) * q ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Euler's product series evaluates a row as the shifted product tail. -/
theorem row_eq (a b q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    (∑' m : ℕ, doubleTerm a b q n m) =
      squareTerm b q n *
        qPochhammerInfinity ((a * q) * q ^ n) q := by
  calc
    (∑' m : ℕ, doubleTerm a b q n m) =
        ∑' m : ℕ, squareTerm b q n *
          Entry_1_4_6.eulerParameterTerm q ((-a) * q ^ n) m :=
      tsum_congr (doubleTerm_eq_rowTerm a b q n)
    _ = squareTerm b q n *
          Entry_1_4_6.eulerParameterSeries q ((-a) * q ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = squareTerm b q n *
          qPochhammerInfinity (-(((-a) * q ^ n)) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q ((-a) * q ^ n) hq]
    _ = squareTerm b q n *
          qPochhammerInfinity ((a * q) * q ^ n) q := by
      congr 2
      ring

/-- Each corrected left summand is one row of the double series. -/
theorem extendedLeftTerm_eq_row (a b q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    extendedLeftTerm a b q n = ∑' m : ℕ, doubleTerm a b q n m := by
  rw [row_eq a b q n hq]
  unfold extendedLeftTerm squareTerm
  ring

/-! ## Total-degree regrouping -/

/-- The finite convolution left on one total-degree antidiagonal. -/
noncomputable def finiteConvolution (a b q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    ((-1 : ℂ) ^ k * b ^ k * a ^ (n - k) *
        q ^ backwardTriangular k) /
      (RNotes.Upstream.finiteQPoch q q k *
        RNotes.Upstream.finiteQPoch q q (n - k))

/-- One convolution summand is its homogeneous Gaussian term divided by the
common Euler product. -/
theorem finiteConvolutionTerm_eq_gaussian (a b q : ℂ) (n k : ℕ)
    (hq : chapterDomain q) (hk : k ≤ n) :
    ((-1 : ℂ) ^ k * b ^ k * a ^ (n - k) *
          q ^ backwardTriangular k) /
        (RNotes.Upstream.finiteQPoch q q k *
          RNotes.Upstream.finiteQPoch q q (n - k)) =
      (RNotes.Upstream.gaussianBinomial q n k *
          q ^ backwardTriangular k * (-1 : ℂ) ^ k *
            b ^ k * a ^ (n - k)) /
        RNotes.Upstream.finiteQPoch q q n := by
  have hkden := finiteEulerPochhammer_ne_zero q hq k
  have hrest := finiteEulerPochhammer_ne_zero q hq (n - k)
  have hnden := finiteEulerPochhammer_ne_zero q hq n
  have hgauss :=
    RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer q n k hk
  have hgauss' :
      RNotes.Upstream.gaussianBinomial q n k *
          RNotes.Upstream.finiteQPoch q q k *
          RNotes.Upstream.finiteQPoch q q (n - k) =
        RNotes.Upstream.finiteQPoch q q n := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hgauss
  have hbase :
      1 /
          (RNotes.Upstream.finiteQPoch q q k *
            RNotes.Upstream.finiteQPoch q q (n - k)) =
        RNotes.Upstream.gaussianBinomial q n k /
          RNotes.Upstream.finiteQPoch q q n := by
    field_simp [hkden, hrest, hnden]
    linear_combination -hgauss'
  calc
    ((-1 : ℂ) ^ k * b ^ k * a ^ (n - k) *
          q ^ backwardTriangular k) /
        (RNotes.Upstream.finiteQPoch q q k *
          RNotes.Upstream.finiteQPoch q q (n - k)) =
      ((-1 : ℂ) ^ k * b ^ k * a ^ (n - k) *
          q ^ backwardTriangular k) *
        (1 /
          (RNotes.Upstream.finiteQPoch q q k *
            RNotes.Upstream.finiteQPoch q q (n - k))) := by ring
    _ = ((-1 : ℂ) ^ k * b ^ k * a ^ (n - k) *
          q ^ backwardTriangular k) *
        (RNotes.Upstream.gaussianBinomial q n k /
          RNotes.Upstream.finiteQPoch q q n) := by rw [hbase]
    _ = (RNotes.Upstream.gaussianBinomial q n k *
          q ^ backwardTriangular k * (-1 : ℂ) ^ k *
            b ^ k * a ^ (n - k)) /
        RNotes.Upstream.finiteQPoch q q n := by ring

/-- The homogeneous finite q-binomial theorem evaluates the whole
convolution. -/
theorem finiteConvolution_eq (a b q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    finiteConvolution a b q n =
      affinePochhammer a b q n /
        RNotes.Upstream.finiteQPoch q q n := by
  calc
    finiteConvolution a b q n =
        affineGaussianSum a b q n /
          RNotes.Upstream.finiteQPoch q q n := by
      rw [finiteConvolution, affineGaussianSum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      exact finiteConvolutionTerm_eq_gaussian a b q n k hq
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = affinePochhammer a b q n /
          RNotes.Upstream.finiteQPoch q q n := by
      rw [affineGaussianSum_eq]

/-- The exponent in the double kernel splits into a total-degree triangular
part and a backward triangular part. -/
theorem square_triangular_totalDegree (n m : ℕ) :
    n ^ 2 + RNotesQseries.triangular m + n * m =
      RNotesQseries.triangular (n + m) + backwardTriangular n := by
  have hn := RNotesQseries.two_mul_triangular n
  have hm := RNotesQseries.two_mul_triangular m
  have hnm := RNotesQseries.two_mul_triangular (n + m)
  have hback := backwardTriangular_add n
  nlinarith

/-- The two signs attached to an antidiagonal reduce to the Euler sign on
the second axis. -/
theorem neg_one_totalDegree (n m : ℕ) :
    (-1 : ℂ) ^ m = (-1 : ℂ) ^ (n + m) * (-1 : ℂ) ^ n := by
  have hsquare : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, show n + n = 2 * n by omega, pow_mul]
    norm_num
  rw [pow_add]
  calc
    (-1 : ℂ) ^ m =
        ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (-1 : ℂ) ^ m := by
      rw [hsquare, one_mul]
    _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ m * (-1 : ℂ) ^ n := by
      ring

/-- On an antidiagonal, the double kernel separates into a total-degree
Euler factor and the finite convolution summand. -/
theorem doubleTerm_totalDegree (a b q : ℂ) (n m k : ℕ)
    (hdegree : n + m = k) :
    doubleTerm a b q n m =
      (-1 : ℂ) ^ k * q ^ RNotesQseries.triangular k *
        (((-1 : ℂ) ^ n * b ^ n * a ^ (k - n) *
            q ^ backwardTriangular n) /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch q q (k - n))) := by
  subst k
  have hexp := square_triangular_totalDegree n m
  have hsign := neg_one_totalDegree n m
  have hpow :
      q ^ (n ^ 2) * q ^ RNotesQseries.triangular m *
          q ^ (n * m) =
        q ^ RNotesQseries.triangular (n + m) *
          q ^ backwardTriangular n := by
    rw [← pow_add, ← pow_add, hexp, pow_add]
  unfold doubleTerm squareTerm Entry_1_4_6.eulerParameterTerm
  rw [show (-a) ^ m = (-1 : ℂ) ^ m * a ^ m by
    rw [show -a = (-1 : ℂ) * a by ring, mul_pow]]
  calc
    b ^ n * q ^ (n ^ 2) / RNotes.Upstream.finiteQPoch q q n *
          ((-1 : ℂ) ^ m * a ^ m *
            q ^ RNotesQseries.triangular m /
              RNotes.Upstream.finiteQPoch q q m) * q ^ (n * m) =
        ((-1 : ℂ) ^ m * b ^ n * a ^ m) *
          (q ^ (n ^ 2) * q ^ RNotesQseries.triangular m *
            q ^ (n * m)) /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch q q m) := by ring
    _ = ((-1 : ℂ) ^ m * b ^ n * a ^ m) *
          (q ^ RNotesQseries.triangular (n + m) *
            q ^ backwardTriangular n) /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch q q m) := by rw [hpow]
    _ = (-1 : ℂ) ^ (n + m) *
          q ^ RNotesQseries.triangular (n + m) *
          (((-1 : ℂ) ^ n * b ^ n * a ^ ((n + m) - n) *
              q ^ backwardTriangular n) /
            (RNotes.Upstream.finiteQPoch q q n *
              RNotes.Upstream.finiteQPoch q q ((n + m) - n))) := by
      rw [show n + m - n = m by omega, hsign]
      ring

/-- One antidiagonal is exactly one corrected right summand. -/
theorem antidiagonalSum_eq_correctedRightTerm (a b q : ℂ) (k : ℕ)
    (hq : chapterDomain q) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a b q p.1 p.2) =
      correctedRightTerm a b q k := by
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a b q p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (-1 : ℂ) ^ k * q ^ RNotesQseries.triangular k *
            (((-1 : ℂ) ^ p.1 * b ^ p.1 * a ^ (k - p.1) *
                q ^ backwardTriangular p.1) /
              (RNotes.Upstream.finiteQPoch q q p.1 *
                RNotes.Upstream.finiteQPoch q q (k - p.1))) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact doubleTerm_totalDegree a b q p.1 p.2 k
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    _ = (-1 : ℂ) ^ k * q ^ RNotesQseries.triangular k *
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            (((-1 : ℂ) ^ p.1 * b ^ p.1 * a ^ (k - p.1) *
                q ^ backwardTriangular p.1) /
              (RNotes.Upstream.finiteQPoch q q p.1 *
                RNotes.Upstream.finiteQPoch q q (k - p.1)))) := by
      rw [Finset.mul_sum]
    _ = (-1 : ℂ) ^ k * q ^ RNotesQseries.triangular k *
          finiteConvolution a b q k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rfl
    _ = correctedRightTerm a b q k := by
      rw [finiteConvolution_eq a b q k hq]
      unfold correctedRightTerm
      ring

/-- Regrouping the absolutely summable double series by total degree gives
the polynomially continued right series. -/
theorem doubleSeries_eq_correctedRightSeries (a b q : ℂ)
    (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, doubleTerm a b q p.1 p.2) =
      correctedRightSeries a b q := by
  have hdouble := doubleTerm_summable a b q hq
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      doubleTerm a b q (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) := by
    exact e.summable_iff.mpr hdouble
  calc
    (∑' p : ℕ × ℕ, doubleTerm a b q p.1 p.2) =
        ∑' x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a b q (x.2 : ℕ × ℕ).1
            (x.2 : ℕ × ℕ).2 := by
      exact (e.tsum_eq
        (fun p : ℕ × ℕ => doubleTerm a b q p.1 p.2)).symm
    _ = ∑' k : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a b q (p : ℕ × ℕ).1 (p : ℕ × ℕ).2 := by
      exact hsigma.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a b q p.1 p.2 := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
        (fun p : ℕ × ℕ => doubleTerm a b q p.1 p.2)
    _ = ∑' k : ℕ, correctedRightTerm a b q k := by
      exact tsum_congr fun k =>
        antidiagonalSum_eq_correctedRightTerm a b q k hq
    _ = correctedRightSeries a b q := by rfl

/-! ## Corrected identity and bridges to the source -/

/-- The two evaluations of the common absolutely summable double series
prove the denominator-free, polynomially continued Entry 1.6.1. -/
theorem correctedIdentity (a b q : ℂ) (hq : chapterDomain q) :
    correctedStatement a b q := by
  have hdouble := doubleTerm_summable a b q hq
  have hiter :
      HasSum (fun n : ℕ => ∑' m : ℕ, doubleTerm a b q n m)
        (∑' p : ℕ × ℕ, doubleTerm a b q p.1 p.2) := by
    exact hdouble.hasSum.prod_fiberwise fun n =>
      (hdouble.prod_factor n).hasSum
  rw [correctedStatement, extendedLeftSeries]
  calc
    (∑' n : ℕ, extendedLeftTerm a b q n) =
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b q n m := by
      exact tsum_congr fun n => extendedLeftTerm_eq_row a b q n hq
    _ = ∑' p : ℕ × ℕ, doubleTerm a b q p.1 p.2 := hiter.tsum_eq
    _ = correctedRightSeries a b q :=
      doubleSeries_eq_correctedRightSeries a b q hq

/-- On the nonzero-`a` locus, the source's right summand is exactly its
homogeneous polynomial continuation. -/
theorem literalRightTerm_eq_corrected (a b q : ℂ) (n : ℕ)
    (ha : a ≠ 0) :
    literalRightTerm a b q n = correctedRightTerm a b q n := by
  unfold literalRightTerm correctedRightTerm
  rw [affinePochhammer_eq_scaled a b q n ha]
  ring

/-- Hence the whole printed right series equals the continued right series. -/
theorem literalRightSeries_eq_corrected (a b q : ℂ) (ha : a ≠ 0) :
    literalRightSeries a b q = correctedRightSeries a b q := by
  rw [literalRightSeries, correctedRightSeries]
  exact tsum_congr fun n => literalRightTerm_eq_corrected a b q n ha

/-- The outside product cancels every regular finite denominator on the
printed left. -/
theorem product_mul_literalLeftSeries (a b q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (a * q) q * literalLeftSeries a b q =
      extendedLeftSeries a b q := by
  rw [literalLeftSeries, extendedLeftSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (a * q) q hq n
  have hqden := finiteEulerPochhammer_ne_zero q hq n
  have hadden := hden n
  rw [hsplit]
  unfold literalLeftTerm extendedLeftTerm
  field_simp [hqden, hadden]

/-- On the literal regular locus, the corrected theorem is precisely the
identity printed in Entry 1.6.1. -/
theorem regularLocusIdentity (a b q : ℂ)
    (hq : chapterDomain q) (hadm : LiteralAdmissible a q) :
    literalStatement a b q := by
  have hcorrected := correctedIdentity a b q hq
  rw [correctedStatement] at hcorrected
  rw [literalStatement,
    product_mul_literalLeftSeries a b q hq hadm.2,
    literalRightSeries_eq_corrected a b q hadm.1]
  exact hcorrected

/-- The two finite-prefix identities state the exact relation between the
source's displayed quotients and the everywhere-defined continuation. -/
theorem relationToSource (a b q : ℂ)
    (hq : chapterDomain q) (hadm : LiteralAdmissible a q) :
    qPochhammerInfinity (a * q) q * literalLeftSeries a b q =
        extendedLeftSeries a b q ∧
      literalRightSeries a b q = correctedRightSeries a b q := by
  exact ⟨product_mul_literalLeftSeries a b q hq hadm.2,
    literalRightSeries_eq_corrected a b q hadm.1⟩

end RNotes.PartII.Chapter01.Entry_1_6_1


