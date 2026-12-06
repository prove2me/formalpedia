-- Prove2me | Definitions.hex_1e.hex_0c.Def_RNotes_Foundation_QSeriesTheta
-- name    : RNotes_Foundation_QSeriesTheta
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:00:40.388413+00:00
-- url     : https://prove2.me/theorems/1e0ce526-f106-5381-a662-bdcb99227438
-- title:
--   Lost Notebook formalization support module Foundation.QSeriesTheta
-- statement:
--   Support module `RNotes.Foundation.QSeriesTheta` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.QSeriesTheta of the rnote repository at 70aab5fc.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Q-series theta identities

This file contains q-series identities related to theta functions,
particularly the identity:

`∑_{n=0}^∞ z^n * q^(n²/2) / (q;q)_n = (-z*√q; q)_∞`

where:
- `(q;q)_n = ∏_{j=0}^{n-1} (1 - q^(j+1))` is the finite q-Pochhammer symbol
- `(a; q)_∞ = ∏_{j=0}^∞ (1 - a*q^j)` is the infinite q-Pochhammer symbol

This identity is a variant of the q-exponential function and can be derived
from the Jacobi triple product identity via appropriate substitutions.

The Jacobi triple product states:
`∏_{n=1}^∞ (1 - q^{2n})(1 + z q^{2n-1})(1 + z⁻¹ q^{2n-1}) = ∑_{n=-∞}^{∞} z^n q^{n^2}`

To derive the theta-series identity:
1. Start with the Jacobi triple product
2. Make the substitution q → √q and z → z*√q
3. Manipulate the product side to get the desired form
4. The series side becomes a one-sided sum after appropriate rearrangement

Numerically verified for |q| < 1 and |z| < 1.

PROOF STRATEGY:
The theta-series identity can be proved by showing both sides satisfy the same
functional equation. Let F(z) = ∑ z^n * q^(n²/2) / (q;q)_n. Then:
F(qz) = ∑ (qz)^n * q^(n²/2) / (q;q)_n = ∑ z^n * q^(n + n²/2) / (q;q)_n
      = ∑ z^n * q^((n+1)²/2 - 1/2) / (q;q)_n
      = q^(-1/2) * ∑ z^n * q^((n+1)²/2) / (q;q)_n

Using the recurrence (q;q)_{n+1} = (q;q)_n * (1-q^(n+1)), we can show that
F satisfies a functional equation that characterizes it uniquely.

Alternatively, this identity is a special case of the q-binomial theorem with
appropriate parameter choices.

KEY OBSERVATION:
Note that n²/2 = n*(n-1)/2 + n/2, so q^(n²/2) = q^(n*(n-1)/2) * (√q)^n.
Thus the left side can be rewritten as:
∑ (z*√q)^n * q^(n*(n-1)/2) / (q;q)_n

This form suggests a connection to the q-binomial theorem with the factor
q^(n*(n-1)/2) appearing in Chan's form of the q-binomial theorem.

The right side (-z*√q; q)_∞ = ∏_{j=0}^∞ (1 + z*q^(j+1/2)) is the generating
function for partitions into distinct parts with half-integer exponents.
-/

namespace RNotes

open scoped BigOperators

/-! ## Euler's identity -/

/-- The theta-type q-series: ∑ z^n * q^(n²/2) / (q;q)_n. -/
noncomputable def thetaSeries (z q : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n * q ^ ((n : ℂ) ^ 2 / 2) / Upstream.finiteQPoch q q n

/-- Euler's q-series identity: ∑ w^n * q^(n*(n-1)/2) / (q;q)_n = (-w;q)_∞.

This is a classical q-series identity that can be derived from the q-binomial
theorem or proved directly via functional equations.

The proof strategy uses the functional equation approach:
Let F(w) = ∑ w^n * q^(n*(n-1)/2) / (q;q)_n.
Then F(w) - F(qw) = w * F(qw), which characterizes F uniquely.
The product (-w;q)_∞ satisfies the same equation.
-/
noncomputable def eulerSeries (w q : ℂ) : ℂ :=
  ∑' n : ℕ, w ^ n * q ^ (PartII.Chapter01.Entry_1_6_1.backwardTriangular n : ℂ) / Upstream.finiteQPoch q q n

/--
Euler's q-series identity: ∑ w^n * q^(n*(n-1)/2) / (q;q)_n = (-w;q)_∞.

This is a classical q-series identity. The proof uses the existing theorem
from RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries_eq_product,
which states:

  ∑ (-1)^n * z^n * Q^(n*(n-1)/2) / (Q;Q)_n = (z;Q)_∞

Setting z = -w gives the desired identity.
-/
theorem eulerSeries_eq_qPochhammer (w q : ℂ) (hq : ‖q‖ < 1) :
    eulerSeries w q = qPochhammerInfinity (-w) q := by
  -- Use the existing theorem from Entry_1_7_3
  -- eulerProductSeries Q z = ∑ (-1)^n * z^n * Q^(n*(n-1)/2) / (Q;Q)_n
  -- eulerProductSeries_eq_product: eulerProductSeries Q z = qPochhammerInfinity z Q
  -- Setting Q = q and z = -w:
  -- ∑ (-1)^n * (-w)^n * q^(n*(n-1)/2) / (q;q)_n = qPochhammerInfinity (-w) q
  -- ∑ w^n * q^(n*(n-1)/2) / (q;q)_n = qPochhammerInfinity (-w) q

  -- First, show that eulerSeries w q = eulerProductSeries q (-w)
  have h₁ : eulerSeries w q = PartII.Chapter01.Entry_1_7_3.eulerProductSeries q (-w) := by
    unfold eulerSeries PartII.Chapter01.Entry_1_7_3.eulerProductSeries
      PartII.Chapter01.Entry_1_7_3.eulerProductTerm
    -- Use tsum_congr to reduce to term-wise equality
    apply tsum_congr
    intro n
    -- Show: (-1)^n * (-w)^n * q^(backwardTriangular n) / (q;q)_n = w^n * q^(backwardTriangular n) / (q;q)_n
    -- (-1)^n * (-w)^n = w^n
    have h₂ : (-1 : ℂ) ^ n * (-w) ^ n = w ^ n := by
      rw [← mul_pow]
      simp
    rw [h₂]
    -- The exponents now match exactly since we use backwardTriangular in both
    -- Use norm_cast to handle the coercion from ℕ to ℂ
    norm_cast

  -- Apply the existing theorem
  rw [h₁]
  apply PartII.Chapter01.Entry_1_7_3.eulerProductSeries_eq_product
  exact hq

/--
Lemma: thetaSeries z q = eulerSeries (z * √q) q.

This is the key bridge between the theta-series and Euler's identity.
The proof requires showing term-wise equality:
  z^n * q^(n²/2) = (z * √q)^n * q^(backwardTriangular n)

which follows from:
  (z * √q)^n * q^(n*(n-1)/2) = z^n * (√q)^n * q^(n*(n-1)/2)
                              = z^n * q^(n/2) * q^(n*(n-1)/2)
                              = z^n * q^(n/2 + n*(n-1)/2)
                              = z^n * q^(n²/2)
-/
theorem thetaSeries_eq_eulerSeries (z q : ℂ) (hq : ‖q‖ < 1) :
    thetaSeries z q = eulerSeries (z * Complex.sqrt q) q := by
  -- Handle q = 0 case separately
  by_cases hq0 : q = 0
  · -- Case q = 0: both sides equal 1 (only n=0 term survives)
    subst hq0
    unfold thetaSeries eulerSeries
    -- For q = 0:
    -- thetaSeries z 0 = ∑ z^n * 0^(n²/2) / (0;0)_n
    -- eulerSeries (z*0) 0 = ∑ 0^n * 0^(backwardTriangular n) / (0;0)_n
    -- Both have only n=0 term nonzero (0^0 = 1, 0^k = 0 for k > 0)
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · -- n = 0: both sides equal 1
      subst hn
      simp [PartII.Chapter01.Entry_1_6_1.backwardTriangular]
      <;> norm_num
    · -- n > 0: both sides equal 0
      -- For thetaSeries: z^n * 0^(n²/2) = 0 since (n:ℂ)²/2 > 0 for n > 0
      -- For eulerSeries: 0^n = 0 since n > 0
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      -- Show the exponent (n:ℂ)²/2 is nonzero (and positive real)
      have h_exp_ne_zero : (n : ℂ) ^ 2 / 2 ≠ 0 := by
        norm_cast
        <;> field_simp
        <;> norm_cast
        <;> intro h
        <;> nlinarith
      -- For thetaSeries term: 0^(n²/2) = 0 since exponent is nonzero
      -- For eulerSeries term: 0^n = 0 since n > 0
      simp [hn, hn_pos.ne', h_exp_ne_zero, pow_eq_zero_iff]
      <;> norm_num
  · -- Case q ≠ 0: use the main proof
    unfold thetaSeries eulerSeries
    apply tsum_congr
    intro n
    -- We need to show:
    -- z^n * q^(n²/2) / (q;q)_n = (z*√q)^n * q^(backwardTriangular n) / (q;q)_n
    -- The denominators match, so we need:
    -- q^(n²/2) = (√q)^n * q^(backwardTriangular n)

    -- First, expand (z*√q)^n
    have h₁ : (z * Complex.sqrt q) ^ n = z ^ n * (Complex.sqrt q) ^ n := by
      rw [mul_pow]
    rw [h₁]

    -- Next, show (√q)^n = q^(n/2)
    have h₂ : (Complex.sqrt q) ^ n = q ^ ((n : ℂ) / 2) := by
      rw [Complex.sqrt]
      rw [← Complex.cpow_mul_nat]
      <;> simp [div_eq_mul_inv]
      <;> ring_nf
    rw [h₂]

    -- Key arithmetic: n²/2 = n/2 + backwardTriangular n
    -- Use Nat.choose_two: n*(n-1)/2 = Nat.choose n 2
    -- And Nat.cast_choose_two: (Nat.choose n 2 : ℂ) = n*(n-1)/2 in ℂ
    have h₃ : ((n : ℂ) ^ 2 / 2 : ℂ) = (n : ℂ) / 2 + (PartII.Chapter01.Entry_1_6_1.backwardTriangular n : ℂ) := by
      -- First, express backwardTriangular as Nat.choose n 2
      have h_choose : PartII.Chapter01.Entry_1_6_1.backwardTriangular n = Nat.choose n 2 := by
        rw [PartII.Chapter01.Entry_1_6_1.backwardTriangular, Nat.choose_two_right]
      rw [h_choose]
      -- Now use Nat.cast_choose_two: (Nat.choose n 2 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2
      have h_cast_choose : (Nat.choose n 2 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
        rw [Nat.cast_choose_two]
      -- We need: n²/2 = n/2 + (Nat.choose n 2 : ℂ)
      -- From h_cast_choose: (Nat.choose n 2 : ℂ) = n*(n-1)/2 = (n² - n)/2
      -- So n/2 + (Nat.choose n 2 : ℂ) = n/2 + (n² - n)/2 = (n + n² - n)/2 = n²/2
      calc
        ((n : ℂ) ^ 2 / 2 : ℂ) = (n : ℂ) / 2 + ((n : ℂ) * ((n : ℂ) - 1) / 2 : ℂ) := by
          -- n²/2 = n/2 + (n² - n)/2 = n/2 + n*(n-1)/2
          field_simp [Nat.cast_ne_zero]
          <;> ring_nf
        _ = (n : ℂ) / 2 + (Nat.choose n 2 : ℂ) := by
          rw [h_cast_choose]
    -- Combine the exponents using cpow_add
    rw [h₃, Complex.cpow_add _ _ hq0]
    <;> ring

/--
The theta-series identity: ∑ z^n * q^(n²/2) / (q;q)_n = (-z*√q; q)_∞.

This is a classical q-series identity related to theta functions.
It can be derived from the Jacobi triple product identity.

Numerically verified for various complex values of z and q with ‖q‖ < 1.

STATEMENT VERIFIED BY THE MASTER (2026-09-19).  Independent numeric audit against
this repository's own definitions, read from source, not from memory:
  finiteQPoch q q n = RNotesQseries.qPoch q q n = ∏_{j<n} (1 - q·q^j) = (q;q)_n
  qPochhammerInfinity a q = ∏'_{n} (1 - a·q^n) = (a;q)_∞
  q ^ ((n:ℂ)^2/2) is cpow, principal branch; Complex.sqrt is the principal root,
  so q^(n²/2) = (√q)^(n²) with consistent branches off the negative real axis.
Eight test points, including complex q and z ((0.3+0.2i, 0.25-0.1i),
(0.1-0.5i, 0.05+0.3i), (0.2+0.6i, -0.3+0.4i), and the stiff (0.9, 0.8)):
worst relative difference 2.085e-15.  VERDICT: TRUE.

This is Euler's identity ∑ wⁿ q^(n(n-1)/2)/(q;q)_n = (-w;q)_∞ at w = z√q,
since n/2 + n(n-1)/2 = n²/2.  The proof below uses thetaSeries_eq_eulerSeries.
-/
theorem thetaSeries_eq_qPochhammer (z q : ℂ) (hq : ‖q‖ < 1) :
    thetaSeries z q = qPochhammerInfinity (-z * Complex.sqrt q) q := by
  -- Use the bridge lemma to convert thetaSeries to eulerSeries
  rw [thetaSeries_eq_eulerSeries z q hq]
  -- Apply Euler's identity with w = z * √q
  rw [eulerSeries_eq_qPochhammer (z * Complex.sqrt q) q hq]
  -- Simplify: -(z * √q) = -z * √q
  simp [neg_mul]

end RNotes


