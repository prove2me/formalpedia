-- Prove2me | Definitions.hex_d2.hex_8d.Def_RNotes_PartII_Chapter01_Entry_1_7_16
-- name    : RNotes_PartII_Chapter01_Entry_1_7_16
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:20:46.303345+00:00
-- url     : https://prove2.me/theorems/d28d5546-0a5f-54ef-bd03-cde75c93dd61
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_16
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_16` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 26 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_16 of the rnote repository at ff7e780a.

import Definitions.hex_4b.hex_d9.Def_RNotes_PartII_Chapter01_Entry_1_7_15

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 1.7.16

Entry 1.7.16, notebook page 28 and printed pages 39--40, defines

    phi(a,x,y) = sum n>=0 a^n x^(n(n+1)/2)/(xy;xy)_n

and claims, under only `|xy|<1`, that

    phi(a,x,y) phi(b,y,x)
      = sum n>=0 product r=1..n (a*x^r+b*y^(n+1-r))/(xy;xy)_n.

The printed analytic domain is insufficient.  For example, `x=2`, `y=0`,
and `a=1` satisfy `|xy|<1`, but the terms of `phi(1,2,0)` do not even tend
to zero.  We retain this as a formal erratum and prove the analytic identity
under the natural corrected hypotheses `|x|<1` and `|y|<1`.

The proof keeps the elementary mechanism visible.  The product of the two
absolutely summable phi series is regrouped by total degree.  On each finite
antidiagonal, the Gaussian-binomial denominator identity and the homogeneous
finite q-binomial theorem evaluate the convolution as the product printed by
the source.  No Heine transformation or higher theta machinery is used.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_16

open RNotes
open scoped BigOperators

/-! ## Source notation and corrected domain -/

/-- The base shared by all finite q-Pochhammer denominators. -/
def base (x y : ℂ) : ℂ := x * y

/-- The domain printed in the book.  It controls only the product `xy` and
does not guarantee convergence of either numerator series. -/
def PrintedDomain (x y : ℂ) : Prop := ‖base x y‖ < 1

/-- The corrected analytic domain.  Separate unit-disk bounds on `x` and
`y` imply the printed base condition and give triangular decay in both phi
factors. -/
def CorrectedDomain (x y : ℂ) : Prop := ‖x‖ < 1 ∧ ‖y‖ < 1

/-- One coefficient of the source's three-argument phi function. -/
noncomputable def phiTerm (a x y : ℂ) (n : ℕ) : ℂ :=
  a ^ n * x ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (base x y) (base x y) n

/-- The analytic phi series used in Entry 1.7.16. -/
noncomputable def phi (a x y : ℂ) : ℂ :=
  ∑' n : ℕ, phiTerm a x y n

/-- The finite numerator printed in the `n`th right-hand summand:
`(a*x+b*y^n)(a*x^2+b*y^(n-1))...(a*x^n+b*y)`. -/
noncomputable def sourceProduct (a b x y : ℂ) (n : ℕ) : ℂ :=
  ∏ r ∈ Finset.range n, (a * x ^ (r + 1) + b * y ^ (n - r))

/-- The source's `n`th right-hand summand. -/
noncomputable def rightTerm (a b x y : ℂ) (n : ℕ) : ℂ :=
  sourceProduct a b x y n /
    RNotes.Upstream.finiteQPoch (base x y) (base x y) n

/-- The right-hand series printed in Entry 1.7.16. -/
noncomputable def rightSeries (a b x y : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b x y n

/-- The literal equality asserted by the entry, separated from its domain. -/
noncomputable def statement (a b x y : ℂ) : Prop :=
  phi a x y * phi b y x = rightSeries a b x y

/-! ## The finite total-degree identity -/

/-- The Gaussian polynomial obtained from the Cauchy product on total degree
`n`.  The exponent of `x` belongs to the first phi factor and the exponent of
`y` to the second. -/
noncomputable def gaussianProductSum (a b x y : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    RNotes.Upstream.gaussianBinomial (base x y) n j *
      a ^ j * b ^ (n - j) *
      x ^ RNotesQseries.triangular j *
      y ^ RNotesQseries.triangular (n - j)

/-- Multiplying the printed product by `y^(n(n-1)/2)` converts it to the
homogeneous affine q-product used in Entry 1.6.1.  This is the denominator-
free algebraic version of the source's temporary negative powers of `y`. -/
theorem backwardPower_mul_sourceProduct (a b x y : ℂ) (n : ℕ) :
    y ^ Entry_1_6_1.backwardTriangular n * sourceProduct a b x y n =
      Entry_1_6_1.affinePochhammer
        (b * y ^ n) (-a * x) (base x y) n := by
  rw [sourceProduct, Entry_1_6_1.affinePochhammer]
  have hsum : ∑ r ∈ Finset.range n, r =
      Entry_1_6_1.backwardTriangular n := by
    simp [Entry_1_6_1.backwardTriangular, Finset.sum_range_id]
  rw [← hsum,
    ← Finset.prod_pow_eq_pow_sum (Finset.range n) (fun r => r) y]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r hr
  have hrn : r ≤ n := Nat.le_of_lt (Finset.mem_range.mp hr)
  rw [base, mul_pow, pow_succ]
  have hyPower : y ^ r * y ^ (n - r) = y ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hrn]
  calc
    y ^ r * (a * (x ^ r * x) + b * y ^ (n - r)) =
        a * x ^ r * x * y ^ r + b * (y ^ r * y ^ (n - r)) := by ring
    _ = a * x ^ r * x * y ^ r + b * y ^ n := by rw [hyPower]
    _ = b * y ^ n - -a * x * (x ^ r * y ^ r) := by ring

/-- Each Gaussian summand produced by the affine q-binomial theorem equals
the corresponding source coefficient after the common backward power of
`y` is restored. -/
theorem affineGaussianTerm_eq (a b x y : ℂ) (n j : ℕ) (hj : j ≤ n) :
    RNotes.Upstream.gaussianBinomial (base x y) n j *
        (base x y) ^ Entry_1_6_1.backwardTriangular j *
        (-1 : ℂ) ^ j * (-a * x) ^ j * (b * y ^ n) ^ (n - j) =
      y ^ Entry_1_6_1.backwardTriangular n *
        (RNotes.Upstream.gaussianBinomial (base x y) n j *
          a ^ j * b ^ (n - j) *
          x ^ RNotesQseries.triangular j *
          y ^ RNotesQseries.triangular (n - j)) := by
  have hexp : Entry_1_6_1.backwardTriangular j + n * (n - j) =
      Entry_1_6_1.backwardTriangular n +
        RNotesQseries.triangular (n - j) := by
    have hjf := RNotesQseries.two_mul_triangular j
    have hrf := RNotesQseries.two_mul_triangular (n - j)
    have hnf := RNotesQseries.two_mul_triangular n
    have hjs := Entry_1_6_1.backwardTriangular_add j
    have hns := Entry_1_6_1.backwardTriangular_add n
    nlinarith [Nat.sub_add_cancel hj]
  rw [base, mul_pow, mul_pow, mul_pow]
  have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
    rw [← pow_add, show j + j = 2 * j by omega, pow_mul]
    norm_num
  have hxPower :
      x ^ Entry_1_6_1.backwardTriangular j * x ^ j =
        x ^ RNotesQseries.triangular j := by
    rw [← pow_add, Entry_1_6_1.backwardTriangular_add]
  have hyPower :
      y ^ Entry_1_6_1.backwardTriangular j * (y ^ n) ^ (n - j) =
        y ^ Entry_1_6_1.backwardTriangular n *
          y ^ RNotesQseries.triangular (n - j) := by
    rw [← pow_mul, ← pow_add, hexp, pow_add]
  calc
    Upstream.gaussianBinomial (x * y) n j *
          (x ^ Entry_1_6_1.backwardTriangular j *
            y ^ Entry_1_6_1.backwardTriangular j) *
          (-1 : ℂ) ^ j * ((-a) ^ j * x ^ j) *
          (b ^ (n - j) * (y ^ n) ^ (n - j)) =
        Upstream.gaussianBinomial (x * y) n j * a ^ j * b ^ (n - j) *
          (x ^ Entry_1_6_1.backwardTriangular j * x ^ j) *
          (y ^ Entry_1_6_1.backwardTriangular j *
            (y ^ n) ^ (n - j)) := by
      rw [show (-a) ^ j = (-1 : ℂ) ^ j * a ^ j by
        rw [show -a = (-1 : ℂ) * a by ring, mul_pow]]
      calc
        Upstream.gaussianBinomial (x * y) n j *
              (x ^ Entry_1_6_1.backwardTriangular j *
                y ^ Entry_1_6_1.backwardTriangular j) *
              (-1 : ℂ) ^ j *
              ((-1 : ℂ) ^ j * a ^ j * x ^ j) *
              (b ^ (n - j) * (y ^ n) ^ (n - j)) =
            ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) *
              (Upstream.gaussianBinomial (x * y) n j * a ^ j *
                b ^ (n - j) *
                (x ^ Entry_1_6_1.backwardTriangular j * x ^ j) *
                (y ^ Entry_1_6_1.backwardTriangular j *
                  (y ^ n) ^ (n - j))) := by ring
        _ = Upstream.gaussianBinomial (x * y) n j * a ^ j *
              b ^ (n - j) *
              (x ^ Entry_1_6_1.backwardTriangular j * x ^ j) *
              (y ^ Entry_1_6_1.backwardTriangular j *
                (y ^ n) ^ (n - j)) := by rw [hsign]; ring
    _ = Upstream.gaussianBinomial (x * y) n j * a ^ j * b ^ (n - j) *
          x ^ RNotesQseries.triangular j *
          (y ^ Entry_1_6_1.backwardTriangular n *
            y ^ RNotesQseries.triangular (n - j)) := by
      rw [hxPower, hyPower]
    _ = y ^ Entry_1_6_1.backwardTriangular n *
          (Upstream.gaussianBinomial (x * y) n j * a ^ j * b ^ (n - j) *
            x ^ RNotesQseries.triangular j *
            y ^ RNotesQseries.triangular (n - j)) := by ring

/-- The finite product printed by Entry 1.7.16 is exactly its Gaussian
total-degree polynomial.  For `y ≠ 0` we cancel the homogeneous scaling used
by the source proof; the removable case `y=0` is evaluated directly. -/
theorem sourceProduct_eq_gaussianProductSum (a b x y : ℂ) (n : ℕ) :
    sourceProduct a b x y n = gaussianProductSum a b x y n := by
  by_cases hy : y = 0
  · subst y
    rw [sourceProduct, gaussianProductSum]
    rw [Finset.sum_eq_single n]
    · simp only [Nat.sub_self, RNotesQseries.triangular_zero,
        pow_zero, mul_one,
        RNotesQseries.PartI.Ch03.gaussianBinom_self]
      have hsum : ∑ r ∈ Finset.range n, (r + 1) =
          RNotesQseries.triangular n := by
        have hback : ∑ r ∈ Finset.range n, r =
            Entry_1_6_1.backwardTriangular n := by
          simp [Entry_1_6_1.backwardTriangular, Finset.sum_range_id]
        calc
          (∑ r ∈ Finset.range n, (r + 1)) =
              (∑ r ∈ Finset.range n, r) +
                ∑ _r ∈ Finset.range n, 1 := by
            rw [← Finset.sum_add_distrib]
          _ = Entry_1_6_1.backwardTriangular n + n := by
            rw [hback]
            simp
          _ = RNotesQseries.triangular n :=
            Entry_1_6_1.backwardTriangular_add n
      calc
        (∏ r ∈ Finset.range n,
            (a * x ^ (r + 1) + b * 0 ^ (n - r))) =
            ∏ r ∈ Finset.range n, (a * x ^ (r + 1)) := by
          apply Finset.prod_congr rfl
          intro r hr
          have hrn : r < n := Finset.mem_range.mp hr
          rw [zero_pow (show n - r ≠ 0 by omega)]
          ring
        _ = a ^ n * ∏ r ∈ Finset.range n, x ^ (r + 1) := by
          rw [Finset.prod_mul_distrib]
          simp
        _ = a ^ n * x ^ RNotesQseries.triangular n := by
          rw [Finset.prod_pow_eq_pow_sum, hsum]
      ring
    · intro j hj hjn
      have hjle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hsub : 0 < n - j := by omega
      have hpos : 0 < RNotesQseries.triangular (n - j) := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - j ≠ 0)
        rw [hr, RNotesQseries.triangular_succ]
        omega
      simp only [base, mul_zero, zero_pow hpos.ne', mul_zero]
    · simp
  · have hyPower : y ^ Entry_1_6_1.backwardTriangular n ≠ 0 :=
      pow_ne_zero _ hy
    apply mul_left_cancel₀ hyPower
    rw [backwardPower_mul_sourceProduct]
    rw [← Entry_1_6_1.affineGaussianSum_eq]
    unfold Entry_1_6_1.affineGaussianSum gaussianProductSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact affineGaussianTerm_eq a b x y n j
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

/-! ## Absolute convergence and Cauchy-product regrouping -/

/-- The corrected domain implies the source's base condition. -/
theorem correctedDomain_printedDomain (x y : ℂ)
    (h : CorrectedDomain x y) : PrintedDomain x y := by
  rw [PrintedDomain, base, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg x) h.1 h.2.le

/-- Each phi series is absolutely summable when its own triangular base is
inside the unit disk.  The denominator inverse is uniformly bounded because
the shared Euler product at `xy` converges to a nonzero limit. -/
theorem phiTerm_summable (a x y : ℂ) (hx : ‖x‖ < 1)
    (hq : PrintedDomain x y) : Summable (phiTerm a x y) := by
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (base x y) (base x y) hq
      (eulerPochhammerInfinity_ne_zero (base x y) hq)
  have hmajor : Summable (fun n : ℕ =>
      C * (‖a‖ ^ n * ‖x ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular
      ‖a‖ x (norm_nonneg a) hx).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [phiTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  calc
    ‖a‖ ^ n * ‖x ^ RNotesQseries.triangular n‖ *
          ‖(RNotes.Upstream.finiteQPoch (base x y) (base x y) n)⁻¹‖ ≤
        ‖a‖ ^ n * ‖x ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (‖a‖ ^ n *
          ‖x ^ RNotesQseries.triangular n‖) := by ring

/-- The Cauchy-product kernel of the two phi series. -/
noncomputable def doubleTerm (a b x y : ℂ) (j k : ℕ) : ℂ :=
  phiTerm a x y j * phiTerm b y x k

/-- The double kernel is absolutely summable on the corrected domain.  Its
norm is exactly the product of the two one-dimensional absolute majorants. -/
theorem doubleTerm_summable (a b x y : ℂ) (h : CorrectedDomain x y) :
    Summable (Function.uncurry (doubleTerm a b x y)) := by
  have hq := correctedDomain_printedDomain x y h
  have hfirst := phiTerm_summable a x y h.1 hq
  have hq' : PrintedDomain y x := by
    simpa [PrintedDomain, base, mul_comm] using hq
  have hsecond := phiTerm_summable b y x h.2 hq'
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖phiTerm a x y p.1‖ * ‖phiTerm b y x p.2‖) :=
    hfirst.norm.mul_of_nonneg hsecond.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨j, k⟩
  simp [doubleTerm, Function.uncurry_apply_pair]

/-- The finite Cauchy convolution on total degree `n`. -/
noncomputable def finiteConvolution (a b x y : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    (a ^ j * b ^ (n - j) *
      x ^ RNotesQseries.triangular j *
      y ^ RNotesQseries.triangular (n - j)) /
      (RNotes.Upstream.finiteQPoch (base x y) (base x y) j *
        RNotes.Upstream.finiteQPoch (base x y) (base x y) (n - j))

/-- One convolution summand acquires the Gaussian coefficient when its two
Euler denominators are combined into the total-degree denominator. -/
theorem finiteConvolutionTerm_eq_gaussian
    (a b x y : ℂ) (n j : ℕ) (h : CorrectedDomain x y) (hj : j ≤ n) :
    (a ^ j * b ^ (n - j) *
        x ^ RNotesQseries.triangular j *
        y ^ RNotesQseries.triangular (n - j)) /
        (RNotes.Upstream.finiteQPoch (base x y) (base x y) j *
          RNotes.Upstream.finiteQPoch (base x y) (base x y) (n - j)) =
      (RNotes.Upstream.gaussianBinomial (base x y) n j *
        a ^ j * b ^ (n - j) *
        x ^ RNotesQseries.triangular j *
        y ^ RNotesQseries.triangular (n - j)) /
        RNotes.Upstream.finiteQPoch (base x y) (base x y) n := by
  have hq := correctedDomain_printedDomain x y h
  have hjDen := finiteEulerPochhammer_ne_zero (base x y) hq j
  have hrDen := finiteEulerPochhammer_ne_zero (base x y) hq (n - j)
  have hnDen := finiteEulerPochhammer_ne_zero (base x y) hq n
  have hgauss := RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer
    (base x y) n j hj
  have hgauss' :
      RNotes.Upstream.gaussianBinomial (base x y) n j *
          RNotes.Upstream.finiteQPoch (base x y) (base x y) j *
          RNotes.Upstream.finiteQPoch (base x y) (base x y) (n - j) =
        RNotes.Upstream.finiteQPoch (base x y) (base x y) n := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hgauss
  field_simp [hjDen, hrDen, hnDen]
  linear_combination -hgauss' *
    (a ^ j * b ^ (n - j) * x ^ RNotesQseries.triangular j *
      y ^ RNotesQseries.triangular (n - j))

/-- The finite convolution is the source product divided by the common
total-degree Euler denominator. -/
theorem finiteConvolution_eq_rightTerm
    (a b x y : ℂ) (n : ℕ) (h : CorrectedDomain x y) :
    finiteConvolution a b x y n = rightTerm a b x y n := by
  rw [finiteConvolution, rightTerm,
    sourceProduct_eq_gaussianProductSum, gaussianProductSum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  exact finiteConvolutionTerm_eq_gaussian a b x y n j h
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

/-- One antidiagonal of the double Cauchy kernel is the printed right-hand
summand of the same total degree. -/
theorem antidiagonalSum_eq_rightTerm
    (a b x y : ℂ) (n : ℕ) (h : CorrectedDomain x y) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, doubleTerm a b x y p.1 p.2) =
      rightTerm a b x y n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    (∑ k ∈ Finset.range n.succ,
        doubleTerm a b x y (k, n - k).1 (k, n - k).2) =
      finiteConvolution a b x y n := by
        rw [finiteConvolution]
        apply Finset.sum_congr rfl
        intro k hk
        unfold doubleTerm phiTerm
        simp [base, mul_comm]
        ring
    _ = rightTerm a b x y n :=
      finiteConvolution_eq_rightTerm a b x y n h

/-- Regrouping the absolutely summable double kernel by total degree gives
the source's right-hand series. -/
theorem doubleSeries_eq_rightSeries
    (a b x y : ℂ) (h : CorrectedDomain x y) :
    (∑' p : ℕ × ℕ, doubleTerm a b x y p.1 p.2) =
      rightSeries a b x y := by
  have hdouble := doubleTerm_summable a b x y h
  let e : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun z : Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n =>
      doubleTerm a b x y (z.2 : ℕ × ℕ).1 (z.2 : ℕ × ℕ).2) :=
    e.summable_iff.mpr hdouble
  calc
    (∑' p : ℕ × ℕ, doubleTerm a b x y p.1 p.2) =
        ∑' z : Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n,
          doubleTerm a b x y (z.2 : ℕ × ℕ).1
            (z.2 : ℕ × ℕ).2 := by
      exact (e.tsum_eq fun p : ℕ × ℕ => doubleTerm a b x y p.1 p.2).symm
    _ = ∑' n : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal n,
          doubleTerm a b x y (p : ℕ × ℕ).1 (p : ℕ × ℕ).2 := by
      exact hsigma.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          doubleTerm a b x y p.1 p.2 := by
      apply tsum_congr
      intro n
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n)
        (fun p : ℕ × ℕ => doubleTerm a b x y p.1 p.2)
    _ = ∑' n : ℕ, rightTerm a b x y n := by
      exact tsum_congr fun n => antidiagonalSum_eq_rightTerm a b x y n h
    _ = rightSeries a b x y := by rfl

/-- The corrected analytic Entry 1.7.16.  The proof is a Cauchy product of
two absolutely summable series followed by finite antidiagonal evaluation. -/
theorem correctedIdentity (a b x y : ℂ) (h : CorrectedDomain x y) :
    statement a b x y := by
  have hdouble := doubleTerm_summable a b x y h
  have hiter :
      HasSum (fun j : ℕ => ∑' k : ℕ, doubleTerm a b x y j k)
        (∑' p : ℕ × ℕ, doubleTerm a b x y p.1 p.2) :=
    hdouble.hasSum.prod_fiberwise fun j => (hdouble.prod_factor j).hasSum
  rw [statement, phi, phi]
  calc
    (∑' j : ℕ, phiTerm a x y j) *
          (∑' k : ℕ, phiTerm b y x k) =
        ∑' j : ℕ, phiTerm a x y j *
          (∑' k : ℕ, phiTerm b y x k) := by rw [tsum_mul_right]
    _ = ∑' j : ℕ, ∑' k : ℕ, doubleTerm a b x y j k := by
      apply tsum_congr
      intro j
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rfl
    _ = ∑' p : ℕ × ℕ, doubleTerm a b x y p.1 p.2 := hiter.tsum_eq
    _ = rightSeries a b x y := doubleSeries_eq_rightSeries a b x y h

/-! ## The printed domain failure and relation to the source -/

/-- At the explicit printed-domain counterexample, the first phi summand is
`2^(n(n+1)/2)`: the zero base makes every finite denominator equal to one. -/
theorem counterexample_phiTerm (n : ℕ) :
    phiTerm 1 2 0 n = (2 : ℂ) ^ RNotesQseries.triangular n := by
  rw [phiTerm]
  simp only [one_pow, one_mul, base, mul_zero]
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  simp

/-- The condition `|xy|<1` printed in Entry 1.7.16 does not imply even the
term test for convergence.  At `x=2,y=0,a=1`, every term has norm at least
one, contradicting the necessary convergence of summable terms to zero. -/
theorem printedDomain_allows_divergent_phi :
    PrintedDomain 2 0 ∧ ¬Summable (phiTerm 1 2 0) := by
  constructor
  · norm_num [PrintedDomain, base]
  · intro hs
    have ht : Filter.Tendsto (fun n : ℕ => ‖phiTerm 1 2 0 n‖)
        Filter.atTop (nhds 0) :=
      by simpa using hs.tendsto_atTop_zero.norm
    have hbound : ∀ᶠ n : ℕ in Filter.atTop,
        (1 : ℝ) ≤ ‖phiTerm 1 2 0 n‖ :=
      Filter.Eventually.of_forall fun n => by
        rw [counterexample_phiTerm, norm_pow]
        norm_num
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hone : Filter.Tendsto (fun _n : ℕ => (1 : ℝ))
        Filter.atTop (nhds 1) := tendsto_const_nhds
    have : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto hone ht hbound
    norm_num at this

/-- On the corrected domain, the theorem implies the source's printed base
condition and proves the literal displayed equality.  The proof route agrees
with the book's finite q-binomial expansion but replaces its unjustified
analytic rearrangement by absolute Cauchy-product summability. -/
theorem relationToSource (a b x y : ℂ) (h : CorrectedDomain x y) :
    PrintedDomain x y ∧ statement a b x y :=
  ⟨correctedDomain_printedDomain x y h, correctedIdentity a b x y h⟩


