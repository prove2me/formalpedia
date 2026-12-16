-- Prove2me | Definitions.hex_4b.hex_f9.Def_RNotes_PartII_Chapter01_Entry_1_7_18
-- name    : RNotes_PartII_Chapter01_Entry_1_7_18
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:24:48.011285+00:00
-- url     : https://prove2.me/theorems/4bf937bc-8f2e-5742-8e39-2a8401f621c0
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_18
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_18` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 22 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_18 of the rnote repository at ff7e780a.

import Definitions.hex_99.hex_e9.Def_RNotes_PartII_Chapter01_Entry_1_7_17

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 1.7.18

Entry 1.7.18, notebook page 31 and printed page 40, asserts that

    1/(1-alpha) + sum n>=1 beta^n /
      product r=0..n, (1-alpha*x^(n-r)*y^r)

is symmetric in `alpha` and `beta`.  The source sets `q=y/x`, invokes the
finite reciprocal expansion (1.7.4), and obtains the double series

    sum n,m>=0 beta^n alpha^m [n+m choose m]_q x^(n*m),

whose symmetry follows by interchanging `n` and `m` and using Gaussian
binomial symmetry.

The printed entry does not state analytic hypotheses.  We preserve its
elementary proof mechanism on an explicit convergence domain: `x` is
nonzero with `|x|<=1`, `|y/x|<1`, and both `|alpha|,|beta|<1`.  These bounds
justify the reciprocal q-binomial expansion and absolute double-series
rearrangement.  The finite denominator conversion and the double-series
symmetry are proved as separate reusable lemmas.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_18

open RNotes
open scoped BigOperators

/-! ## Printed expression and corrected analytic domain -/

/-- The base `q=y/x` introduced in the source proof.  Its use as an ordinary
complex quotient requires the explicit nonzero condition on `x` below. -/
noncomputable def base (x y : ℂ) : ℂ := y / x

/-- A sufficient analytic domain for the source's double-series argument.
The bound `|x|<=1` keeps `|alpha*x^n|<1` uniformly, while the two parameter
disk bounds make the final bivariate geometric majorant summable. -/
def CorrectedDomain (alpha beta x y : ℂ) : Prop :=
  x ≠ 0 ∧ ‖x‖ ≤ 1 ∧ ‖base x y‖ < 1 ∧ ‖alpha‖ < 1 ∧ ‖beta‖ < 1

/-- The finite denominator in the `n`th printed summand, including both
endpoints `1-alpha*x^n` and `1-alpha*y^n`. -/
noncomputable def sourceDenominator (alpha x y : ℂ) (n : ℕ) : ℂ :=
  ∏ r ∈ Finset.range (n + 1),
    (1 - alpha * x ^ (n - r) * y ^ r)

/-- The unified `n`th source summand.  At `n=0` it is exactly
`1/(1-alpha)`, so the isolated first term and the printed sum from `n=1`
become one natural-number series. -/
noncomputable def sourceTerm (alpha beta x y : ℂ) (n : ℕ) : ℂ :=
  beta ^ n / sourceDenominator alpha x y n

/-- The source expression whose symmetry is asserted by Entry 1.7.18. -/
noncomputable def sourceSeries (alpha beta x y : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm alpha beta x y n

/-- The literal symmetry statement, separated from the corrected domain used
to prove convergence and justify the source's rearrangement. -/
noncomputable def statement (alpha beta x y : ℂ) : Prop :=
  sourceSeries alpha beta x y = sourceSeries beta alpha x y

/-! ## Converting the printed denominator to a finite q-Pochhammer product -/

/-- For `r<=n`, the source monomial is exactly
`x^n*(y/x)^r=x^(n-r)y^r`.  This is the finite algebra behind the substitution
`q=y/x`; the nonzero hypothesis prevents division by a vanished power of
`x`. -/
theorem sourceMonomial_eq_baseMonomial
    (x y : ℂ) (n r : ℕ) (hx : x ≠ 0) (hr : r ≤ n) :
    x ^ n * base x y ^ r = x ^ (n - r) * y ^ r := by
  rw [base, div_pow]
  have hxr : x ^ r ≠ 0 := pow_ne_zero r hx
  calc
    x ^ n * (y ^ r / x ^ r) =
        (x ^ (n - r) * x ^ r) * (y ^ r / x ^ r) := by
      rw [← pow_add, Nat.sub_add_cancel hr]
    _ = x ^ (n - r) * y ^ r := by
      field_simp [hxr]

/-- The product printed in the denominator is the finite q-Pochhammer symbol
`(alpha*x^n;y/x)_(n+1)`.  The proof compares all `n+1` factors using
`sourceMonomial_eq_baseMonomial`; no infinite-series reasoning is involved. -/
theorem sourceDenominator_eq_finiteQPoch
    (alpha x y : ℂ) (n : ℕ) (hx : x ≠ 0) :
    sourceDenominator alpha x y n =
      RNotes.Upstream.finiteQPoch (alpha * x ^ n) (base x y) (n + 1) := by
  rw [sourceDenominator, finiteQPoch_eq_prod_range]
  apply Finset.prod_congr rfl
  intro r hr
  have hrn : r ≤ n := by
    have := Finset.mem_range.mp hr
    omega
  rw [mul_assoc,
    ← sourceMonomial_eq_baseMonomial x y n r hx hrn]
  ring

/-- The unified source summand in the q-Pochhammer notation used in the
source proof after setting `q=y/x`. -/
theorem sourceTerm_eq_qPochhammerTerm
    (alpha beta x y : ℂ) (n : ℕ) (hx : x ≠ 0) :
    sourceTerm alpha beta x y n =
      beta ^ n /
        RNotes.Upstream.finiteQPoch (alpha * x ^ n) (base x y) (n + 1) := by
  rw [sourceTerm, sourceDenominator_eq_finiteQPoch alpha x y n hx]

/-! ## The symmetric Gaussian double series -/

/-- One term of the double series produced by equation (1.7.4).  The first
index is the exponent of `beta`, the second the exponent of `alpha`; the
q-binomial coefficient is later identified with `[n+m choose m]_q`. -/
noncomputable def doubleTerm
    (alpha beta q x : ℂ) (n m : ℕ) : ℂ :=
  qBinomialCoefficient (q ^ (n + 1)) q m *
    beta ^ n * alpha ^ m * x ^ (n * m)

/-- The q-binomial coefficient in `doubleTerm` is the Gaussian coefficient
`[n+m choose m]_q`.  This is the exact coefficient conversion used between
the source's third and fourth displayed lines. -/
theorem doubleTerm_coefficient_eq_gaussian
    (alpha beta q x : ℂ) (n m : ℕ) (hq : ‖q‖ < 1) :
    doubleTerm alpha beta q x n m =
      RNotes.Upstream.gaussianBinomial q (n + m) m *
        beta ^ n * alpha ^ m * x ^ (n * m) := by
  rw [doubleTerm,
    Entry_1_6_4.power_qBinomialCoefficient_eq_gaussian q n m hq]

/-- Swapping the two indices together with `alpha` and `beta` leaves one
double-series term unchanged.  Gaussian symmetry supplies the coefficient
equality, and commutativity supplies `n*m=m*n`. -/
theorem doubleTerm_swap
    (alpha beta q x : ℂ) (n m : ℕ) (hq : ‖q‖ < 1) :
    doubleTerm alpha beta q x n m =
      doubleTerm beta alpha q x m n := by
  rw [doubleTerm_coefficient_eq_gaussian alpha beta q x n m hq,
    doubleTerm_coefficient_eq_gaussian beta alpha q x m n hq]
  have hsymm := RNotes.Upstream.gaussianBinomial_symm
    q (n + m) m (by omega)
  rw [hsymm, show n + m - m = n by omega]
  rw [show m + n = n + m by omega, Nat.mul_comm m n]
  ring

/-- The totalized double-series value used to expose the symmetry.  Its
analytic meaning is supplied by `doubleTerm_summable` on the corrected
domain. -/
noncomputable def doubleSeries (alpha beta q x : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, doubleTerm alpha beta q x p.1 p.2

/-- The Gaussian double kernel is absolutely summable when `|q|<1`,
`|x|<=1`, and both parameter norms are below one.  A uniform bound for the
power q-binomial coefficients reduces the norm to a product of two geometric
series; the mixed factor `|x|^(n*m)` is at most one. -/
theorem doubleTerm_summable
    (alpha beta q x : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ ≤ 1)
    (ha : ‖alpha‖ < 1) (hb : ‖beta‖ < 1) :
    Summable (Function.uncurry (doubleTerm alpha beta q x)) := by
  obtain ⟨C, hC0, hC⟩ :=
    Entry_1_6_4.exists_power_qBinomialCoefficient_norm_bound q hq
  have hbeta : Summable (fun n : ℕ => ‖beta‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg beta) hb
  have halpha : Summable (fun m : ℕ => ‖alpha‖ ^ m) :=
    summable_geometric_of_lt_one (norm_nonneg alpha) ha
  have hmajor : Summable (fun p : ℕ × ℕ =>
      (C * ‖beta‖ ^ p.1) * ‖alpha‖ ^ p.2) :=
    (hbeta.mul_left C).mul_of_nonneg halpha
      (fun _ => mul_nonneg hC0 (pow_nonneg (norm_nonneg beta) _))
      (fun _ => pow_nonneg (norm_nonneg alpha) _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  rw [Function.uncurry_apply_pair, doubleTerm,
    norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have hxpow : ‖x‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg x) hx
  calc
    ‖qBinomialCoefficient (q ^ (n + 1)) q m‖ * ‖beta‖ ^ n *
          ‖alpha‖ ^ m * ‖x‖ ^ (n * m) ≤
        C * ‖beta‖ ^ n * ‖alpha‖ ^ m * 1 := by
      gcongr
      exact hC (n + 1) m
    _ = (C * ‖beta‖ ^ n) * ‖alpha‖ ^ m := by ring

/-- The double-series value is symmetric in `alpha` and `beta`.  Reindexing
by the product-coordinate swap is legitimate independently of summability,
and `doubleTerm_swap` proves termwise equality after that reindexing. -/
theorem doubleSeries_symm
    (alpha beta q x : ℂ) (hq : ‖q‖ < 1) :
    doubleSeries alpha beta q x = doubleSeries beta alpha q x := by
  let e : ℕ × ℕ ≃ ℕ × ℕ := Equiv.prodComm ℕ ℕ
  calc
    doubleSeries alpha beta q x =
        ∑' p : ℕ × ℕ, doubleTerm beta alpha q x (e p).1 (e p).2 := by
      rw [doubleSeries]
      apply tsum_congr
      rintro ⟨n, m⟩
      exact doubleTerm_swap alpha beta q x n m hq
    _ = doubleSeries beta alpha q x := by
      rw [doubleSeries]
      exact e.tsum_eq (fun p : ℕ × ℕ =>
        doubleTerm beta alpha q x p.1 p.2)

/-! ## Analytic realization of the source proof -/

/-- The corrected domain is invariant under swapping `alpha` and `beta`.
This permits the same row expansion on both sides of the claimed symmetry. -/
theorem correctedDomain_swap
    (alpha beta x y : ℂ) (h : CorrectedDomain alpha beta x y) :
    CorrectedDomain beta alpha x y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- On the corrected domain, `|alpha*x^n|<1` for every `n`.  This is the
parameter bound required to apply the analytic reciprocal q-binomial theorem
to each finite denominator. -/
theorem parameterPower_norm_lt_one
    (alpha x : ℂ) (n : ℕ) (hx : ‖x‖ ≤ 1) (ha : ‖alpha‖ < 1) :
    ‖alpha * x ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hxpow : ‖x‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
  calc
    ‖alpha‖ * ‖x‖ ^ n ≤ ‖alpha‖ * 1 :=
      mul_le_mul_of_nonneg_left hxpow (norm_nonneg alpha)
    _ = ‖alpha‖ := by ring
    _ < 1 := ha

/-- Equation (1.7.4) expands one source row into the corresponding row of
the Gaussian double series.  The finite denominator bridge supplies the
q-Pochhammer notation, and the analytic q-binomial theorem supplies the
absolutely convergent inner sum. -/
theorem sourceTerm_eq_doubleRow
    (alpha beta x y : ℂ) (n : ℕ)
    (h : CorrectedDomain alpha beta x y) :
    sourceTerm alpha beta x y n =
      ∑' m : ℕ, doubleTerm alpha beta (base x y) x n m := by
  rw [sourceTerm_eq_qPochhammerTerm alpha beta x y n h.1]
  have hparameter := parameterPower_norm_lt_one
    alpha x n h.2.1 h.2.2.2.1
  have hreciprocal :=
    Entry_1_6_4.reciprocal_finiteQPoch_eq_qBinomialSeries
      (alpha * x ^ n) (base x y) (n + 1) h.2.2.1 hparameter
  calc
    beta ^ n /
          RNotes.Upstream.finiteQPoch (alpha * x ^ n) (base x y) (n + 1) =
        beta ^ n *
          (1 / RNotes.Upstream.finiteQPoch
            (alpha * x ^ n) (base x y) (n + 1)) := by ring
    _ = beta ^ n * qBinomialSeries
          ((base x y) ^ (n + 1)) (base x y) (alpha * x ^ n) := by
      rw [hreciprocal]
    _ = ∑' m : ℕ, doubleTerm alpha beta (base x y) x n m := by
      rw [qBinomialSeries, ← tsum_mul_left]
      apply tsum_congr
      intro m
      unfold qBinomialTerm doubleTerm
      rw [mul_pow, pow_mul]
      ring

/-- The source series equals the symmetric Gaussian double series on the
corrected domain.  Absolute summability justifies assembling the rowwise
q-binomial expansions into a product-indexed sum. -/
theorem sourceSeries_eq_doubleSeries
    (alpha beta x y : ℂ) (h : CorrectedDomain alpha beta x y) :
    sourceSeries alpha beta x y =
      doubleSeries alpha beta (base x y) x := by
  have hdouble := doubleTerm_summable alpha beta (base x y) x
    h.2.2.1 h.2.1 h.2.2.2.1 h.2.2.2.2
  have hiter :
      HasSum (fun n : ℕ =>
        ∑' m : ℕ, doubleTerm alpha beta (base x y) x n m)
        (∑' p : ℕ × ℕ,
          doubleTerm alpha beta (base x y) x p.1 p.2) :=
    hdouble.hasSum.prod_fiberwise fun n =>
      (hdouble.prod_factor n).hasSum
  rw [sourceSeries, doubleSeries]
  calc
    (∑' n : ℕ, sourceTerm alpha beta x y n) =
        ∑' n : ℕ, ∑' m : ℕ,
          doubleTerm alpha beta (base x y) x n m := by
      exact tsum_congr fun n => sourceTerm_eq_doubleRow alpha beta x y n h
    _ = ∑' p : ℕ × ℕ,
          doubleTerm alpha beta (base x y) x p.1 p.2 := hiter.tsum_eq

/-! ## Domain defect, corrected theorem, and source relation -/

/-- With no parameter restrictions, the source series need not converge.
At `alpha=0,beta=2,x=y=0`, every finite denominator is one and the terms are
`2^n`, which fail the necessary term test. -/
theorem unrestricted_parameters_allow_divergence :
    ¬Summable (sourceTerm 0 2 0 0) := by
  intro hs
  have ht : Filter.Tendsto (fun n : ℕ => ‖sourceTerm 0 2 0 0 n‖)
      Filter.atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) ≤ ‖sourceTerm 0 2 0 0 n‖ :=
    Filter.Eventually.of_forall fun n => by
      simp [sourceTerm, sourceDenominator]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hone : Filter.Tendsto (fun _n : ℕ => (1 : ℝ))
      Filter.atTop (nhds 1) := tendsto_const_nhds
  have : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hone ht hbound
  norm_num at this

/-- Entry 1.7.18 under explicit sufficient convergence hypotheses.  Both
source series are identified with the same Gaussian double series after the
coordinate swap; the final symmetry is finite Gaussian-binomial symmetry,
exactly as in the source proof. -/
theorem correctedIdentity
    (alpha beta x y : ℂ) (h : CorrectedDomain alpha beta x y) :
    statement alpha beta x y := by
  rw [statement,
    sourceSeries_eq_doubleSeries alpha beta x y h,
    sourceSeries_eq_doubleSeries beta alpha x y
      (correctedDomain_swap alpha beta x y h)]
  exact doubleSeries_symm alpha beta (base x y) x h.2.2.1

/-- Source-fidelity certificate for Entry 1.7.18.  The first conjunct is the
finite substitution `q=y/x`; the second is the rowwise equation-(1.7.4)
double-series expansion; the third is the corrected symmetric identity.
Thus the formal proof follows the book route while making every convergence
and division requirement explicit. -/
theorem relationToSource
    (alpha beta x y : ℂ) (h : CorrectedDomain alpha beta x y) :
    (∀ n : ℕ, sourceDenominator alpha x y n =
      RNotes.Upstream.finiteQPoch
        (alpha * x ^ n) (base x y) (n + 1)) ∧
      sourceSeries alpha beta x y =
        doubleSeries alpha beta (base x y) x ∧
      statement alpha beta x y := by
  exact ⟨fun n => sourceDenominator_eq_finiteQPoch alpha x y n h.1,
    sourceSeries_eq_doubleSeries alpha beta x y h,
    correctedIdentity alpha beta x y h⟩

end RNotes.PartII.Chapter01.Entry_1_7_18


