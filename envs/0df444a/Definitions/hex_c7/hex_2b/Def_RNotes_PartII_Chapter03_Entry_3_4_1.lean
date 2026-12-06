-- Prove2me | Definitions.hex_c7.hex_2b.Def_RNotes_PartII_Chapter03_Entry_3_4_1
-- name    : RNotes_PartII_Chapter03_Entry_3_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:45:27.818367+00:00
-- url     : https://prove2.me/theorems/c72baa48-d9a4-5938-aab2-bb3e59728dcb
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_1
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 120 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_1 of the rnote repository at 10f18208.

import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_55.hex_5c.Def_RNotes_Foundation_FiniteWatson
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_b4.hex_af.Def_RNotes_PartII_Chapter01_Entry_1_7_2
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_d1.hex_ea.Def_RNotes_PartII_Chapter02_LimitingSearsThomae

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.4.1

Ramanujan joins two unilateral series into one bilateral series and then
specializes Bailey's transformation (3.2.4).  In the specialization the base
is `q²`, Bailey's parameter `a` is replaced by `a²`, and
`(c,d,e,f)=(aq,a,-q/τ,-aq)`; the limit `τ → 0` produces the quadratic
weight `aⁿqⁿ²`.  The remaining bilateral theta sum splits termwise into the
two `f`-functions printed on the right.

The phrase "any complex number" attached to `a` is not literally correct.
The display contains `1/a`, `q²/a`, and `a⁻³`, and even a nonzero `a` can
make a finite denominator vanish.  We separate the source's stated disk from
the nonzero-parameter and denominator conditions required by ordinary
quotient notation.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_1

open RNotes
open RNotes.Foundation.FiniteWatson

/-! ## Source statement and regular locus -/

/-- The only global analytic condition in force at Entry 3.4.1 is the
chapter convention `|q|<1`; the source says that `a` is arbitrary. -/
def printedDomain (_a q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The minimal nonzero-parameter correction forced by the displayed
reciprocals.  Denominator regularity is recorded separately below. -/
def sourceDomain (a q : ℂ) : Prop :=
  printedDomain a q ∧ a ≠ 0

/-- Regularity of every denominator family displayed in Entry 3.4.1.

The first two clauses cover the finite products in the two unilateral
series.  The final three clauses make the infinite-product/theta quotient on
the right literal.  Some infinite clauses can later be derived from stronger
norm assumptions, but listing the source denominators individually keeps the
formal statement auditable. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch (a * q) q (2 * n) ≠ 0) ∧
  (∀ n : ℕ, Upstream.finiteQPoch (-q / a) (q ^ 2) n ≠ 0) ∧
  qPochhammerInfinity (a * q) q ≠ 0 ∧
  qPochhammerInfinity (-q / a) (q ^ 2) ≠ 0 ∧
  ramanujanTheta a (q ^ 2 / a) ≠ 0

/-- The printed domain permits `a=0`, although several displayed parameters
then contain division by `a`. -/
theorem printedDomain_allows_zero_parameter :
    ∃ a q : ℂ, printedDomain a q ∧ a = 0 := by
  exact ⟨0, 0, by norm_num [printedDomain], rfl⟩

/-- Nonzero `a` does not repair the source domain by itself.  At
`(a,q)=(2,1/2)`, the first denominator at `n=1` contains `1-aq=0`. -/
theorem sourceDomain_not_denominatorAdmissible :
    ∃ a q : ℂ, sourceDomain a q ∧ ¬ DenominatorAdmissible a q := by
  refine ⟨2, 1 / 2, ?_, ?_⟩
  · norm_num [sourceDomain, printedDomain, Complex.norm_real]
  · intro h
    have hpole := h.1 1
    norm_num [Upstream.finiteQPoch] at hpole

/-- The first unilateral summand in (3.4.1). -/
noncomputable def firstTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q) (q ^ 2) n /
      Upstream.finiteQPoch (a * q) q (2 * n) *
    a ^ n * q ^ (n ^ 2)

/-- The first unilateral series in (3.4.1). -/
noncomputable def firstSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstTerm a q n

/-- The second source summand, with its printed index written as `m+1` so
that the series is indexed by all natural numbers. -/
noncomputable def secondTerm (a q : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch (1 / a) q (2 * (m + 1)) /
      Upstream.finiteQPoch (-q / a) (q ^ 2) (m + 1) *
    q ^ (m + 1)

/-- The second unilateral series in (3.4.1), corresponding to source
indices `n ≥ 1`. -/
noncomputable def secondSeries (a q : ℂ) : ℂ :=
  ∑' m : ℕ, secondTerm a q m

/-! ## Absolute convergence of the two source series -/

/-- The quadratic weight in the first series is exactly a standard
unilateral theta term with base `q²`. -/
theorem quadraticWeight_eq_thetaNatTerm (a q : ℂ) (n : ℕ) :
    a ^ n * q ^ (n ^ 2) = thetaNatTerm (a * q) (q ^ 2) n := by
  induction n with
  | zero => simp [thetaNatTerm]
  | succ n ih =>
      rw [thetaNatTerm_succ, ← ih, pow_succ]
      have hsquare : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      rw [hsquare, pow_add]
      have hodd : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
        rw [pow_add, pow_one, ← pow_mul]
        ring
      rw [hodd]
      ring

/-- The first unilateral series converges absolutely: both finite-product
coefficients are uniformly bounded and `q^(n²)` supplies theta decay. -/
theorem firstTerm_summable {a q : ℂ}
    (h : sourceDomain a q) (hden : DenominatorAdmissible a q) :
    Summable (firstTerm a q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-a * q) (q ^ 2) hq2
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a * q) q h.1 hden.2.2.1
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (-a * q) (q ^ 2) 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch (a * q) q 0)⁻¹).trans (hC₂ 0)
  have hmajor : Summable
      (fun n : ℕ => (C₁ * C₂) * ‖thetaNatTerm (a * q) (q ^ 2) n‖) :=
    (summable_thetaNatTerm (a * q) (q ^ 2) hq2).norm.mul_left (C₁ * C₂)
  apply hmajor.of_norm_bounded
  intro n
  have hweight : ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) =
      ‖thetaNatTerm (a * q) (q ^ 2) n‖ := by
    simpa only [norm_mul, norm_pow] using
      congrArg norm (quadraticWeight_eq_thetaNatTerm a q n)
  rw [firstTerm, norm_mul, norm_mul, norm_pow, norm_pow,
    div_eq_mul_inv, norm_mul]
  have hcoeff :
      ‖Upstream.finiteQPoch (-a * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (a * q) q (2 * n))⁻¹‖ ≤ C₁ * C₂ :=
    mul_le_mul (hC₁ n) (hC₂ (2 * n)) (norm_nonneg _) hC₁0
  calc
    ‖Upstream.finiteQPoch (-a * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (a * q) q (2 * n))⁻¹‖ *
          ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) =
        (‖Upstream.finiteQPoch (-a * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (a * q) q (2 * n))⁻¹‖) *
          (‖a‖ ^ n * ‖q‖ ^ (n ^ 2)) := by ring
    _ = (‖Upstream.finiteQPoch (-a * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (a * q) q (2 * n))⁻¹‖) *
          ‖thetaNatTerm (a * q) (q ^ 2) n‖ := by rw [hweight]
    _ ≤ (C₁ * C₂) * ‖thetaNatTerm (a * q) (q ^ 2) n‖ :=
      mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- The second unilateral series converges absolutely by ordinary geometric
decay after uniform bounds on its numerator and reciprocal denominator. -/
theorem secondTerm_summable {a q : ℂ}
    (h : sourceDomain a q) (hden : DenominatorAdmissible a q) :
    Summable (secondTerm a q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (1 / a) q h.1
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q / a) (q ^ 2) hq2 hden.2.2.2.1
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (1 / a) q 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch (-q / a) (q ^ 2) 0)⁻¹).trans (hC₂ 0)
  have hmajor : Summable
      (fun n : ℕ => (C₁ * C₂ * ‖q‖) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) h.1).mul_left
      (C₁ * C₂ * ‖q‖)
  apply hmajor.of_norm_bounded
  intro n
  rw [secondTerm, norm_mul, norm_pow, div_eq_mul_inv, norm_mul]
  have hcoeff :
      ‖Upstream.finiteQPoch (1 / a) q (2 * (n + 1))‖ *
          ‖(Upstream.finiteQPoch (-q / a) (q ^ 2) (n + 1))⁻¹‖ ≤
        C₁ * C₂ :=
    mul_le_mul (hC₁ (2 * (n + 1))) (hC₂ (n + 1))
      (norm_nonneg _) hC₁0
  calc
    ‖Upstream.finiteQPoch (1 / a) q (2 * (n + 1))‖ *
          ‖(Upstream.finiteQPoch (-q / a) (q ^ 2) (n + 1))⁻¹‖ *
          ‖q‖ ^ (n + 1) =
        ‖Upstream.finiteQPoch (1 / a) q (2 * (n + 1))‖ *
          ‖(Upstream.finiteQPoch (-q / a) (q ^ 2) (n + 1))⁻¹‖ *
          (‖q‖ ^ n * ‖q‖) := by rw [pow_succ ‖q‖ n]
    _ ≤
        (C₁ * C₂) * (‖q‖ ^ n * ‖q‖) :=
      mul_le_mul_of_nonneg_right hcoeff
        (mul_nonneg (pow_nonneg (norm_nonneg q) n) (norm_nonneg q))
    _ = C₁ * C₂ * ‖q‖ * ‖q‖ ^ n := by ring

/-- The two theta functions in the numerator on the right of (3.4.1). -/
noncomputable def thetaCombination (a q : ℂ) : ℂ :=
  ramanujanTheta (a ^ 3 * q ^ 2) (a⁻¹ ^ 3 * q ^ 4) +
    a * ramanujanTheta (a ^ 3 * q ^ 4) (a⁻¹ ^ 3 * q ^ 2)

/-- The denominator displayed on the right of (3.4.1). -/
noncomputable def sourceProductDenominator (a q : ℂ) : ℂ :=
  qPochhammerInfinity (a * q) q *
    qPochhammerInfinity (-q / a) (q ^ 2) *
      ramanujanTheta a (q ^ 2 / a)

/-- Entry 3.4.1 in the source's two-unilateral-series presentation. -/
noncomputable def statement (a q : ℂ) : Prop :=
  firstSeries a q + secondSeries a q =
    Chapter01.Entry_1_6_6.psi q * thetaCombination a q /
      sourceProductDenominator a q

/-! ## Elimination of the negative bilateral indices -/

/-- Reversing a finite q-Pochhammer product converts a parameter shifted by
`q⁻ⁿ` into an ordinary positive-index product.  This is the finite algebra
behind the negative-index convention used in equation (3.1.1). -/
theorem finiteQPoch_reverse (x q : ℂ) (hx : x ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (x * q⁻¹ ^ n) q n =
      (-x) ^ n * q⁻¹ ^ (n * (n + 1) / 2) *
        Upstream.finiteQPoch (q / x) q n := by
  rw [finiteQPoch_eq_prod_range,
    ← Finset.prod_range_reflect
      (fun k => 1 - (x * q⁻¹ ^ n) * q ^ k) n]
  rw [finiteQPoch_eq_prod_range]
  have hfactor : ∀ k ∈ Finset.range n,
      1 - (x * q⁻¹ ^ n) * q ^ (n - 1 - k) =
        ((-x) * q⁻¹ ^ (k + 1)) * (1 - (q / x) * q ^ k) := by
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have hkn : k + 1 ≤ n := by omega
    have hsplit : n = (k + 1) + (n - 1 - k) := by omega
    have hcancel : q⁻¹ ^ (n - 1 - k) * q ^ (n - 1 - k) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (n - 1 - k) hq)]
    have hpower : q⁻¹ ^ n * q ^ (n - 1 - k) = q⁻¹ ^ (k + 1) := by
      rw [hsplit, pow_add]
      have hexp : k + 1 + (n - 1 - k) - 1 - k = n - 1 - k := by omega
      rw [hexp, mul_assoc, hcancel, mul_one]
    rw [show x * q⁻¹ ^ n * q ^ (n - 1 - k) =
        x * (q⁻¹ ^ n * q ^ (n - 1 - k)) by ring, hpower]
    rw [pow_succ]
    field_simp [hx, hq]
    have hkinv : q ^ k * q⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
    simp only [one_div]
    calc
      q - x * q⁻¹ ^ k = q * (q ^ k * q⁻¹ ^ k) - x * q⁻¹ ^ k := by
        rw [hkinv]
        ring
      _ = -(q⁻¹ ^ k * (x - q * q ^ k)) := by ring
  calc
    ∏ k ∈ Finset.range n, (1 - (x * q⁻¹ ^ n) * q ^ (n - 1 - k)) =
        ∏ k ∈ Finset.range n,
          (((-x) * q⁻¹ ^ (k + 1)) * (1 - (q / x) * q ^ k)) := by
      exact Finset.prod_congr rfl hfactor
    _ = (∏ k ∈ Finset.range n, ((-x) * q⁻¹ ^ (k + 1))) *
        ∏ k ∈ Finset.range n, (1 - (q / x) * q ^ k) := by
      rw [Finset.prod_mul_distrib]
    _ = (-x) ^ n * q⁻¹ ^ (n * (n + 1) / 2) *
        ∏ k ∈ Finset.range n, (1 - (q / x) * q ^ k) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_pow_eq_pow_sum]
      congr 2
      congr 1
      calc
        ∑ k ∈ Finset.range n, (k + 1) =
            (∑ k ∈ Finset.range n, k) + n := by simp [Finset.sum_add_distrib]
        _ = ∑ k ∈ Finset.range (n + 1), k := by
          rw [Finset.sum_range_succ]
        _ = (n + 1) * n / 2 := Finset.sum_range_id (n + 1)
        _ = n * (n + 1) / 2 := by rw [Nat.mul_comm]

/-- The negative-index q-Pochhammer quotient occurring after the two source
series are joined.  The positive natural `n` represents the bilateral index
`-n`; this definition expands the standard convention entirely into finite
products. -/
noncomputable def negativeBilateralTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch ((a * q) * q⁻¹ ^ (2 * n)) q (2 * n) /
      Upstream.finiteQPoch ((-a * q) * (q ^ 2)⁻¹ ^ n) (q ^ 2) n *
    a⁻¹ ^ n * q ^ (n ^ 2)

/-- Factors a quotient of two product blocks without assuming the passive
second denominator is nonzero.  The zero branch is handled using Lean's
totalized division; the regular branch cancels the two blocks separately. -/
private theorem quotient_block_factor
    {K : Type*} [Field K]
    (A B P Q : K) (hB : B ≠ 0) :
    (A * P) / (B * Q) = (A / B) * (P / Q) := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · have hBQ : B * Q ≠ 0 := mul_ne_zero hB hQ
    have hAB : A / B * B = A := by
      exact ((div_eq_iff hB).1 rfl).symm
    have hPQ : P / Q * Q = P := by
      exact ((div_eq_iff hQ).1 rfl).symm
    apply (div_eq_iff hBQ).2
    calc
      A * P = (A / B * B) * (P / Q * Q) := by rw [hAB, hPQ]
      _ = (A / B * (P / Q)) * (B * Q) := by ac_rfl

/-- The scalar expression left after the two reversed finite products are
treated as opaque numerator and denominator blocks. -/
private noncomputable def negativeBilateralScalarExpression
    (a q P Q : ℂ) (N : ℕ) : ℂ :=
    ((a * q) ^ (2 * N) * q⁻¹ ^ (N * (2 * N + 1)) * P) /
          ((a * q) ^ N * q⁻¹ ^ (N * (N + 1)) * Q) *
        a⁻¹ ^ N * q ^ (N ^ 2)

/-- The scalar cancellation left after both reversed finite products have
been separated.  Treating the two finite products as atoms prevents the
kernel from normalizing a large quotient containing their definitions. -/
private theorem negativeBilateral_scalar
    (a q P Q : ℂ) (N : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    negativeBilateralScalarExpression a q P Q N =
      (P / Q) * q ^ N := by
  unfold negativeBilateralScalarExpression
  have haq : a * q ≠ 0 := mul_ne_zero ha hq
  let A : ℂ := (a * q) ^ (2 * N) * q⁻¹ ^ (N * (2 * N + 1))
  let B : ℂ := (a * q) ^ N * q⁻¹ ^ (N * (N + 1))
  change (A * P) / (B * Q) * a⁻¹ ^ N * q ^ (N ^ 2) =
    (P / Q) * q ^ N
  have h2N : 2 * N = N + N := by omega
  have hExp : N * (2 * N + 1) = N * (N + 1) + N ^ 2 := by ring
  have haqPow : (a * q) ^ (2 * N) = (a * q) ^ N * (a * q) ^ N := by
    calc
      (a * q) ^ (2 * N) = (a * q) ^ (N + N) := by
        exact congrArg (fun m : ℕ => (a * q) ^ m) h2N
      _ = (a * q) ^ N * (a * q) ^ N := by rw [pow_add]
  have hqPow :
      q⁻¹ ^ (N * (2 * N + 1)) =
        q⁻¹ ^ (N * (N + 1)) * q⁻¹ ^ (N ^ 2) := by
    calc
      q⁻¹ ^ (N * (2 * N + 1)) =
          q⁻¹ ^ (N * (N + 1) + N ^ 2) := by
        exact congrArg (fun m : ℕ => q⁻¹ ^ m) hExp
      _ = q⁻¹ ^ (N * (N + 1)) * q⁻¹ ^ (N ^ 2) := by rw [pow_add]
  let T : ℂ := (a * q) ^ N * q⁻¹ ^ (N ^ 2)
  have hA : A = B * T := by
    dsimp [A, B, T]
    rw [haqPow, hqPow]
    ac_rfl
  have hB : B ≠ 0 := by
    dsimp [B]
    exact mul_ne_zero (pow_ne_zero N haq)
      (pow_ne_zero (N * (N + 1)) (inv_ne_zero hq))
  have hquot : A / B = T := by
    rw [hA]
    exact mul_div_cancel_left₀ T hB
  have haCancel : a⁻¹ ^ N * a ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N ha)]
  have hqCancel : q⁻¹ ^ (N ^ 2) * q ^ (N ^ 2) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (N ^ 2) hq)]
  have htail : T * a⁻¹ ^ N * q ^ (N ^ 2) = q ^ N := by
    dsimp [T]
    rw [mul_pow]
    calc
      (a ^ N * q ^ N * q⁻¹ ^ (N ^ 2)) * a⁻¹ ^ N * q ^ (N ^ 2) =
          (a⁻¹ ^ N * a ^ N) *
            (q⁻¹ ^ (N ^ 2) * q ^ (N ^ 2)) * q ^ N := by ac_rfl
      _ = q ^ N := by rw [haCancel, hqCancel]; simp
  have hscalar : A / B * a⁻¹ ^ N * q ^ (N ^ 2) = q ^ N := by
    rw [hquot]
    exact htail
  rw [quotient_block_factor A B P Q hB]
  calc
    (A / B * (P / Q)) * a⁻¹ ^ N * q ^ (N ^ 2) =
        (P / Q) * (A / B * a⁻¹ ^ N * q ^ (N ^ 2)) := by ac_rfl
    _ = (P / Q) * q ^ N := by rw [hscalar]

/-- An even power removes the sign introduced by reversing a finite
q-Pochhammer product. -/
private theorem neg_pow_two_mul (x : ℂ) (N : ℕ) :
    (-x) ^ (2 * N) = x ^ (2 * N) := by
  rw [neg_pow]
  simp

/-- The doubled sign in the reversed denominator restores the original
parameter. -/
private theorem neg_neg_mul (a q : ℂ) : -(-a * q) = a * q := by
  ring

/-- The numerator parameter after finite-product reversal simplifies without
normalizing the surrounding quotient. -/
private theorem q_div_mul_self (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) :
    q / (a * q) = 1 / a := by
  field_simp [ha, hq]

/-- The denominator parameter after finite-product reversal simplifies
without exposing the finite products to `field_simp`. -/
private theorem q_sq_div_neg_mul (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) :
    q ^ 2 / (-a * q) = -q / a := by
  field_simp [ha, hq]

/-- The triangular exponent for an even index has no residual division. -/
private theorem triangular_two_mul (N : ℕ) :
    2 * N * (2 * N + 1) / 2 = N * (2 * N + 1) := by
  rw [show 2 * N * (2 * N + 1) = 2 * (N * (2 * N + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- Reexpresses the triangular inverse power at base `q²` as a single power
at base `q`. -/
private theorem sq_inv_pow_triangular (q : ℂ) (N : ℕ) :
    (q ^ 2)⁻¹ ^ (N * (N + 1) / 2) = q⁻¹ ^ (N * (N + 1)) := by
  have htriDouble : 2 * (N * (N + 1) / 2) = N * (N + 1) :=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one N)
  calc
    (q ^ 2)⁻¹ ^ (N * (N + 1) / 2) =
        (q⁻¹ ^ 2) ^ (N * (N + 1) / 2) := by
          simp only [inv_pow]
    _ = q⁻¹ ^ (2 * (N * (N + 1) / 2)) := by rw [pow_mul]
    _ = q⁻¹ ^ (N * (N + 1)) := by rw [htriDouble]

/-- The literal result of reversing both finite products in a negative
bilateral coefficient, before simplifying parameters or exponents. -/
private noncomputable def negativeBilateralReversedRaw
    (a q : ℂ) (N : ℕ) : ℂ :=
  ((-(a * q)) ^ (2 * N) * q⁻¹ ^ (2 * N * (2 * N + 1) / 2) *
        Upstream.finiteQPoch (q / (a * q)) q (2 * N)) /
      ((-(-a * q)) ^ N * (q ^ 2)⁻¹ ^ (N * (N + 1) / 2) *
        Upstream.finiteQPoch (q ^ 2 / (-a * q)) (q ^ 2) N) *
    a⁻¹ ^ N * q ^ (N ^ 2)

/-- Product reversal alone converts the original negative coefficient into
the raw expression, without asking the simplifier to normalize the rest of
the quotient. -/
private theorem negativeBilateralTerm_eq_raw (a q : ℂ)
    (ha : a ≠ 0) (hq : q ≠ 0) (N : ℕ) :
    negativeBilateralTerm a q N = negativeBilateralReversedRaw a q N := by
  have haq : a * q ≠ 0 := mul_ne_zero ha hq
  have hneg : -a * q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) hq
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  unfold negativeBilateralTerm negativeBilateralReversedRaw
  rw [finiteQPoch_reverse (a * q) q haq hq (2 * N)]
  rw [finiteQPoch_reverse (-a * q) (q ^ 2) hneg hq2 N]

/-- Parameter and exponent normalization of the raw reversed coefficient.
The final scalar cancellation is delegated to `negativeBilateral_scalar`, so
the two finite products remain opaque atoms. -/
private theorem negativeBilateralReversedRaw_eq_quotient (a q : ℂ)
    (ha : a ≠ 0) (hq : q ≠ 0) (N : ℕ) :
    negativeBilateralReversedRaw a q N =
      Upstream.finiteQPoch (1 / a) q (2 * N) /
        Upstream.finiteQPoch (-q / a) (q ^ 2) N * q ^ N := by
  let P := Upstream.finiteQPoch (1 / a) q (2 * N)
  let Q := Upstream.finiteQPoch (-q / a) (q ^ 2) N
  have hnormalize :
      negativeBilateralReversedRaw a q N =
        negativeBilateralScalarExpression a q P Q N := by
    unfold negativeBilateralReversedRaw negativeBilateralScalarExpression
    dsimp only [P, Q]
    rw [neg_pow_two_mul (a * q) N,
      neg_neg_mul a q,
      q_div_mul_self a q ha hq,
      q_sq_div_neg_mul a q ha hq,
      triangular_two_mul N,
      sq_inv_pow_triangular q N]
  exact hnormalize.trans (negativeBilateral_scalar a q P Q N ha hq)

/-- Reversing the two finite products in a negative bilateral coefficient
leaves the quotient and power printed in the second unilateral series.  The
index is kept abstract here so the algebra does not repeatedly normalize a
successor expression. -/
private theorem negativeBilateralTerm_eq_reversed (a q : ℂ)
    (ha : a ≠ 0) (hq : q ≠ 0) (N : ℕ) :
    negativeBilateralTerm a q N =
      Upstream.finiteQPoch (1 / a) q (2 * N) /
        Upstream.finiteQPoch (-q / a) (q ^ 2) N * q ^ N := by
  exact (negativeBilateralTerm_eq_raw a q ha hq N).trans
    (negativeBilateralReversedRaw_eq_quotient a q ha hq N)

/-- Equation (3.1.1) at the parameters of Entry 3.4.1: the bilateral
coefficient at index `-n` is exactly the source's second summand at index
`n`.  This is a finite product identity, independent of convergence. -/
theorem negativeBilateralTerm_eq_secondTerm (a q : ℂ)
    (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    negativeBilateralTerm a q (n + 1) = secondTerm a q n := by
  simpa only [secondTerm] using
    negativeBilateralTerm_eq_reversed a q ha hq (n + 1)

/-! ## Reassembly as the bilateral series used by Bailey -/

/-- The bilateral coefficient in Entry 3.4.1, with the negative indices
expanded through `negativeBilateralTerm` rather than an opaque integer
q-Pochhammer convention. -/
noncomputable def baileyBilateralTerm (a q : ℂ) : ℤ → ℂ :=
  Int.rec (firstTerm a q) (fun m => negativeBilateralTerm a q (m + 1))

/-- The bilateral series to which Ramanujan applies the limiting Bailey
transformation. -/
noncomputable def baileyBilateralSeries (a q : ℂ) : ℂ :=
  ∑' n : ℤ, baileyBilateralTerm a q n

/-- Absolute convergence of both printed unilateral series gives absolute
convergence of their reassembled bilateral series. -/
theorem baileyBilateralTerm_summable {a q : ℂ}
    (h : sourceDomain a q) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    Summable (baileyBilateralTerm a q) := by
  apply (firstTerm_summable h hden).int_rec
  exact (secondTerm_summable h hden).congr fun m =>
    (negativeBilateralTerm_eq_secondTerm a q h.2 hq0 m).symm

/-- The two source sums are exactly the nonnegative and strictly negative
halves of the bilateral series.  This formalizes the first displayed
equality in the proof of (3.4.1). -/
theorem baileyBilateralSeries_eq_sourceSeries {a q : ℂ}
    (h : sourceDomain a q) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    baileyBilateralSeries a q = firstSeries a q + secondSeries a q := by
  have hfirst := firstTerm_summable h hden
  have hsecond := secondTerm_summable h hden
  have hnegative : Summable (fun m => negativeBilateralTerm a q (m + 1)) :=
    hsecond.congr fun m =>
      (negativeBilateralTerm_eq_secondTerm a q h.2 hq0 m).symm
  unfold baileyBilateralSeries baileyBilateralTerm firstSeries secondSeries
  rw [tsum_int_rec hfirst hnegative]
  congr 1
  exact tsum_congr fun m => negativeBilateralTerm_eq_secondTerm a q h.2 hq0 m

/-! ## Polynomial model of the `τ → 0` specialization -/

open Chapter02.LimitingSearsThomae

/-- The nonnegative `2ψ2` summand before the limit in Ramanujan's proof. -/
noncomputable def twoPsiTwoPositiveTerm (a q τ : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q / τ) (q ^ 2) n *
      Upstream.finiteQPoch (-a * q) (q ^ 2) n /
    (Upstream.finiteQPoch (a * q) (q ^ 2) n *
      Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n) *
    (a * τ) ^ n

/-- Homogenized form of the same summand.  The reciprocal parameter is
replaced by `inverseParameterDeformation`, so this expression remains
defined at the limiting value `t=0`.  Here `t=-τ/q`. -/
noncomputable def leftDeformationTerm (a q t : ℂ) (n : ℕ) : ℂ :=
  (-a * q) ^ n * inverseParameterDeformation (q ^ 2) t n *
      Upstream.finiteQPoch (-a * q) (q ^ 2) n /
    Upstream.finiteQPoch (a * q) q (2 * n)

/-- Away from `τ=0`, the homogenized term is exactly the literal `2ψ2`
term after the coordinate change `t=-τ/q`. -/
theorem twoPsiTwoPositiveTerm_eq_leftDeformationTerm
    (a q τ : ℂ) (hq : q ≠ 0) (hτ : τ ≠ 0) (n : ℕ) :
    twoPsiTwoPositiveTerm a q τ n =
      leftDeformationTerm a q (-τ / q) n := by
  have ht : -τ / q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hτ) hq
  have hparam : 1 / (-τ / q) = -q / τ := by field_simp [hq, hτ]
  have hhom := finitePoch_inv_mul_pow_eq_deformation
    (q ^ 2) (-τ / q) ht n
  rw [hparam] at hhom
  have hscale : a * τ = (-a * q) * (-τ / q) := by field_simp [hq]
  have hden := Chapter01.Entry_1_7_2.finiteQPoch_even_odd (a * q) q n
  have hshift : (a * q) * q = a * q ^ 2 := by ring
  rw [hshift] at hden
  unfold twoPsiTwoPositiveTerm leftDeformationTerm
  rw [hden, hscale, mul_pow, ← hhom]
  ring

/-- The homogenized left term at `t=0` is precisely the first source
summand.  Thus the quadratic weight `aⁿqⁿ²` is not inserted by hand: it is
the endpoint of the reciprocal q-Pochhammer polynomial. -/
theorem leftDeformationTerm_zero (a q : ℂ) (n : ℕ) :
    leftDeformationTerm a q 0 n = firstTerm a q n := by
  rw [leftDeformationTerm, inverseParameterDeformation_at_zero]
  have hsign : (-a * q) ^ n * (-1 : ℂ) ^ n = (a * q) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [show
      (-a * q) ^ n *
          ((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2) *
            Upstream.finiteQPoch (-a * q) (q ^ 2) n =
        (((-a * q) ^ n * (-1 : ℂ) ^ n) *
          (q ^ 2) ^ Nat.choose n 2) *
            Upstream.finiteQPoch (-a * q) (q ^ 2) n by ring,
    hsign]
  have hweight :
      (a * q) ^ n * (q ^ 2) ^ Nat.choose n 2 =
        a ^ n * q ^ (n ^ 2) := by
    simpa [thetaNatTerm] using (quadraticWeight_eq_thetaNatTerm a q n).symm
  unfold firstTerm
  rw [show
      (a * q) ^ n * (q ^ 2) ^ Nat.choose n 2 *
          Upstream.finiteQPoch (-a * q) (q ^ 2) n =
        Upstream.finiteQPoch (-a * q) (q ^ 2) n *
          ((a * q) ^ n * (q ^ 2) ^ Nat.choose n 2) by ring,
    hweight]
  ring

/-! ## Negative-index deformation cores

After recentering the terminating Watson sum at its midpoint, the negative
indices are written as `-(m+1)`.  Their limiting factors differ from the
nonnegative block, so they are homogenized separately before the finite
centered identity is assembled. -/

/-- The homogenized negative-index term on the left of the centered Watson
identity.  The positive natural number `m` represents bilateral index `-m`.
At `t=0`, its two base-`q²` numerator products recombine into the length
`2m` base-`q` product occurring in Ramanujan's second unilateral series. -/
noncomputable def leftNegativeDeformationTerm
    (a q t : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch (1 / a) (q ^ 2) m *
      Upstream.finiteQPoch (q / a) (q ^ 2) m /
    (Upstream.finiteQPoch (q ^ 2 * t) (q ^ 2) m *
      Upstream.finiteQPoch (-q / a) (q ^ 2) m) *
    q ^ m

/-- At the homogeneous endpoint, the negative left core is exactly the
second source summand.  The index shift records that the bilateral negative
half starts at `-1`, whereas `secondTerm` starts at natural index zero. -/
theorem leftNegativeDeformationTerm_zero_eq_secondTerm
    (a q : ℂ) (m : ℕ) :
    leftNegativeDeformationTerm a q 0 (m + 1) = secondTerm a q m := by
  have hsplit :=
    Chapter01.Entry_1_7_2.finiteQPoch_even_odd (1 / a) q (m + 1)
  have hodd : (1 / a) * q = q / a := by ring
  rw [hodd] at hsplit
  unfold leftNegativeDeformationTerm secondTerm
  simp only [mul_zero]
  have hzero : Upstream.finiteQPoch 0 (q ^ 2) (m + 1) = 1 := by
    simp [Upstream.finiteQPoch]
  rw [hzero, one_mul]
  rw [← hsplit]

/-- The homogenized negative-index term on the very-well-poised side of the
centered Watson identity.  The factor `-(a⁻¹ ^ 3)` and the deformation at
`a²t` retain the sign and cubic power produced by reversing the negative
q-Pochhammer blocks; the final `q²` power carries their quadratic weight. -/
noncomputable def rightNegativeDeformationTerm
    (a q t : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q ^ 2 / a) (q ^ 2) m /
      (Upstream.finiteQPoch (-1 / a) (q ^ 2) m *
        Upstream.finiteQPoch (q ^ 2 * t) (q ^ 2) m) *
    (-(a⁻¹ ^ 3)) ^ m *
    inverseParameterDeformation (q ^ 2) (a ^ 2 * t) m *
    (q ^ 2) ^ (m ^ 2)

/-- The endpoint of the negative right deformation, before telescoping its
shifted finite-product quotient.  The two signs from the cubic power and the
inverse-parameter deformation cancel, while the triangular and quadratic
base-`q²` powers combine to `q^(m(3m-1))`. -/
theorem rightNegativeDeformationTerm_zero (a q : ℂ) (m : ℕ) :
    rightNegativeDeformationTerm a q 0 m =
      Upstream.finiteQPoch (-q ^ 2 / a) (q ^ 2) m /
          Upstream.finiteQPoch (-1 / a) (q ^ 2) m *
        (a⁻¹ ^ 3) ^ m * q ^ (m * (3 * m - 1)) := by
  rw [rightNegativeDeformationTerm]
  simp only [mul_zero]
  rw [inverseParameterDeformation_at_zero]
  have hzero : Upstream.finiteQPoch 0 (q ^ 2) m = 1 := by
    simp [Upstream.finiteQPoch]
  rw [hzero, mul_one]
  have hsign : (-(a⁻¹ ^ 3)) ^ m * (-1 : ℂ) ^ m =
      (a⁻¹ ^ 3) ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  rw [show
      RNotesQseries.qPoch (-q ^ 2 / a) (q ^ 2) m /
            RNotesQseries.qPoch (-1 / a) (q ^ 2) m *
          (-(a⁻¹ ^ 3)) ^ m *
            ((-1 : ℂ) ^ m * (q ^ 2) ^ Nat.choose m 2) *
          (q ^ 2) ^ (m ^ 2) =
        RNotesQseries.qPoch (-q ^ 2 / a) (q ^ 2) m /
            RNotesQseries.qPoch (-1 / a) (q ^ 2) m *
          (((-(a⁻¹ ^ 3)) ^ m * (-1 : ℂ) ^ m) *
            ((q ^ 2) ^ Nat.choose m 2 * (q ^ 2) ^ (m ^ 2))) by ring,
    hsign, ← pow_add]
  have hexp : 2 * (Nat.choose m 2 + m ^ 2) = m * (3 * m - 1) := by
    by_cases hm : m = 0
    · simp [hm]
    · have hchoose : 2 * Nat.choose m 2 = m * (m - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one m)
      have hdecomp : 3 * m - 1 = (m - 1) + 2 * m := by omega
      calc
        2 * (Nat.choose m 2 + m ^ 2) =
            2 * Nat.choose m 2 + 2 * m ^ 2 := by ring
        _ = m * (m - 1) + 2 * m ^ 2 := by rw [hchoose]
        _ = m * ((m - 1) + 2 * m) := by ring
        _ = m * (3 * m - 1) := by rw [hdecomp]
  have hqexp :
      (q ^ 2) ^ (Nat.choose m 2 + m ^ 2) =
        q ^ (m * (3 * m - 1)) := by
    rw [← pow_mul, hexp]
  rw [hqexp]
  ring

/-! ## Finite Cauchy corrections after recentering

The terminating Watson identity will be used at length `2N` and recentered
at `k=N`.  Reversing the finite q-Pochhammer blocks leaves four correction
factors, one for each side and sign of the centered index.  They tend to one
only in the later `N → ∞` passage; retaining them here is essential for the
exact fixed-radius identity. -/

/-- The positive-index correction on the `4phi3` side after `k=N+n`.
It records the two finite Cauchy tails left by the terminating parameter and
the reciprocal parameter `-a*t*(q²)^N/q`. -/
noncomputable def cauchyLeftPositiveCorrection
    (a q t : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (q * Q ^ N) Q n *
      inverseParameterDeformation Q (Q ^ N) n /
    (Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
      inverseParameterDeformation Q (-a * t * Q ^ N / q) n)

/-- The strictly-negative correction on the `4phi3` side.  Its positive
magnitude `m` represents centered index `-m`; the factor with parameter
`-a*t*q*(q²)^N` is the finite remnant of the reciprocal specialization. -/
noncomputable def cauchyLeftNegativeCorrection
    (a q t : ℂ) (N m : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (-a * t * q * Q ^ N) Q m *
      inverseParameterDeformation Q (Q ^ N) m /
    (Upstream.finiteQPoch (Q ^ (N + 1)) Q m *
      inverseParameterDeformation Q (Q ^ N / q) m)

/-- The positive-index correction on the square-root-free `8phi7` side.
The two deformations are the reciprocal forms of the centered `A=a²` and
unit terminating blocks; the explicit triangular power clears their common
inverse-base monomial. -/
noncomputable def cauchyRightPositiveCorrection
    (a q : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2
  inverseParameterDeformation Q (Q ^ N / A) n *
      inverseParameterDeformation Q (Q ^ N) n /
    (Q ^ (2 * Nat.choose n 2) *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
      Upstream.finiteQPoch (A * Q ^ (N + 1)) Q n)

/-- The strictly-negative correction on the square-root-free `8phi7` side.
Its two reciprocal deformations exchange the roles of `A` and `A⁻¹` under
reflection about the midpoint of the terminating sum. -/
noncomputable def cauchyRightNegativeCorrection
    (a q : ℂ) (N m : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2
  inverseParameterDeformation Q (Q ^ N) m *
      inverseParameterDeformation Q (A * Q ^ N) m /
    (Q ^ (2 * Nat.choose m 2) *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q m *
      Upstream.finiteQPoch (Q ^ (N + 1) / A) Q m)

/-- The finite product prefactor left by Watson's transformation after the
Entry 3.4.1 substitution.  At `t=0`, division by `1+a` is the radius-`N`
prefix of `baileyPrefactor`; no infinite product occurs in this definition. -/
noncomputable def finiteBaileyPrefactorCore
    (a q t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2
  Upstream.finiteQPoch (q / a) Q N *
      Upstream.finiteQPoch (Q / a) Q N *
      Upstream.finiteQPoch (A * Q * t) Q N *
      Upstream.finiteQPoch (-a * q) Q N /
    (Upstream.finiteQPoch (A * Q) Q N *
      Upstream.finiteQPoch (Q / A) Q N *
      Upstream.finiteQPoch q Q N *
      Upstream.finiteQPoch (-a * q * t) Q N)

/-! ## Exact centered finite Watson identity

Before identifying the four centered blocks with the deformation cores and
their Cauchy corrections, we record the exact specialization and reindexing
of the conventional finite Watson transformation.  This layer changes only
coordinates: base `Q=q²`, Bailey parameter `A*(Q⁻¹)^(2N)`, length
`2N`, and `(b,c,d,e)=((a*q)Q⁻ᴺ,aQ⁻ᴺ,(1/t)Q⁻ᴺ,(-a*q)Q⁻ᴺ)`.
These radius-dependent shifts are the finite Cauchy inputs; omitting them
would produce a different terminating Watson identity. -/

/-- The specialized conventional `4phi3` term at centered integer index
`j`; the terminating natural index is `N+j`.  Values outside the centered
range are harmless total extensions and are never used by the finite sums. -/
noncomputable def centeredWatsonFourPhiTerm
    (a q t : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  let Q := q ^ 2
  watsonStandardFourPhiTerm
    (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
    ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
    ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N)
    (2 * N) (Int.toNat ((N : ℤ) + j))

/-- The corresponding square-root-free `8phi7` term at centered integer
index `j`, using the same natural coordinate `N+j`. -/
noncomputable def centeredWatsonEightPhiTerm
    (a q t : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  let Q := q ^ 2
  watsonStandardEightPhiTerm
    (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
    ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
    ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N)
    (2 * N) (Int.toNat ((N : ℤ) + j))

/-- The specialized conventional square-root-free `8phi7` coefficient
before recentering.  This natural-index view is the right-side analogue of
`entryCauchyFourSourceTerm` and isolates all later Cauchy algebra from the
integer-coordinate conversion. -/
noncomputable def entryCauchyEightSourceTerm
    (a q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  watsonStandardEightPhiTerm
    (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
    ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
    ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) k

/-- A nonnegative centered `8phi7` index `n` is the natural terminating
index `N+n`. -/
theorem centeredWatsonEightPhiTerm_natCast_eq_entry
    (a q t : ℂ) (N n : ℕ) :
    centeredWatsonEightPhiTerm a q t N (n : ℤ) =
      entryCauchyEightSourceTerm a q t N (N + n) := by
  unfold centeredWatsonEightPhiTerm entryCauchyEightSourceTerm
  dsimp only
  rw [show Int.toNat ((N : ℤ) + (n : ℤ)) = N + n by omega]

/-- A strict negative centered `8phi7` index `Int.negSucc r` is the natural
terminating index `N-1-r`. -/
theorem centeredWatsonEightPhiTerm_negSucc_eq_entry
    (a q t : ℂ) (N r : ℕ) (hr : r < N) :
    centeredWatsonEightPhiTerm a q t N (Int.negSucc r) =
      entryCauchyEightSourceTerm a q t N (N - 1 - r) := by
  have hidx : Int.toNat ((N : ℤ) + Int.negSucc r) = N - 1 - r := by
    rw [Int.negSucc_eq]
    omega
  unfold centeredWatsonEightPhiTerm entryCauchyEightSourceTerm
  dsimp only
  rw [hidx]

/-- Numerator of the specialized square-root-free `8phi7` coefficient after
all scalar parameters are normalized.  Repeated upper/lower factors are
deliberately retained: cancelling them would lose the singular loci needed
for polynomial continuation. -/
noncomputable def entryCauchyEightRawNum
    (a q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  let S := a ^ 2 * Q⁻¹ ^ (2 * N)
  (1 - S * Q ^ (2 * k)) *
    Upstream.finiteQPoch S Q k *
    Upstream.finiteQPoch ((a * q) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch (a * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch ((1 / t) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch (Q⁻¹ ^ (2 * N)) Q k *
    (-a * t * Q ^ (2 * N + 1)) ^ k

/-- Denominator of the same normalized specialized `8phi7` coefficient.
The factors with parameters `(a*q)Q⁻ᴺ` and `(-a*q)Q⁻ᴺ` occur on both sides
of the quotient and remain explicit. -/
noncomputable def entryCauchyEightRawDen
    (a q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  let S := a ^ 2 * Q⁻¹ ^ (2 * N)
  (1 - S) *
    Upstream.finiteQPoch Q Q k *
    Upstream.finiteQPoch ((a * q) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch ((a ^ 2 * Q * t) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch (a ^ 2 * Q) Q k

/-- Quotient bookkeeping for the raw very-well-poised coefficient.  Passing
the finite products as opaque arguments prevents normalization tactics from
expanding their parameter algebra. -/
private theorem eightRawQuotient_algebra
    {K : Type*} [Field K]
    (V W U₁ U₂ U₃ U₄ U₅ U₆ D₁ D₂ D₃ D₄ D₅ D₆ Z : K) :
    V / W * ((U₁ * U₂ * U₃ * U₄ * U₅ * U₆) /
        (D₁ * D₂ * D₃ * D₄ * D₅ * D₆)) * Z =
      (V * U₁ * U₂ * U₃ * U₄ * U₅ * U₆ * Z) /
        (W * D₁ * D₂ * D₃ * D₄ * D₅ * D₆) := by
  ring

/-- Scalar normalization of the specialized conventional `8phi7` term.
No finite q-Pochhammer product is cancelled in this coordinate change. -/
theorem entryCauchyEightSourceTerm_eq_raw
    (a q t : ℂ) (N k : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    entryCauchyEightSourceTerm a q t N k =
      entryCauchyEightRawNum a q t N k /
        entryCauchyEightRawDen a q t N k := by
  let Q : ℂ := q ^ 2
  let S : ℂ := a ^ 2 * Q⁻¹ ^ (2 * N)
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hlower₁ : S * Q / ((a * q) * Q⁻¹ ^ N) =
      (a * q) * Q⁻¹ ^ N := by
    dsimp [S, Q]
    field_simp [ha, hq]
    ring
  have hlower₂ : S * Q / (a * Q⁻¹ ^ N) =
      (a * Q) * Q⁻¹ ^ N := by
    dsimp [S, Q]
    field_simp [ha, hq]
    ring
  have hlower₃ : S * Q / ((1 / t) * Q⁻¹ ^ N) =
      (a ^ 2 * Q * t) * Q⁻¹ ^ N := by
    dsimp [S, Q]
    field_simp [ha, hq, ht]
    ring
  have hlower₄ : S * Q / ((-a * q) * Q⁻¹ ^ N) =
      (-a * q) * Q⁻¹ ^ N := by
    dsimp [S, Q]
    field_simp [ha, hq]
    ring
  have hlast : S * Q ^ (2 * N + 1) = a ^ 2 * Q := by
    have hcancel : Q⁻¹ ^ (2 * N) * Q ^ (2 * N) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ)]
    dsimp [S]
    rw [pow_succ]
    calc
      a ^ 2 * Q⁻¹ ^ (2 * N) * (Q ^ (2 * N) * Q) =
          a ^ 2 * (Q⁻¹ ^ (2 * N) * Q ^ (2 * N)) * Q := by ring
      _ = a ^ 2 * Q := by rw [hcancel]; ring
  have harg :
      S ^ 2 * Q ^ (2 * N + 2) /
          (((a * q) * Q⁻¹ ^ N) * (a * Q⁻¹ ^ N) *
            ((1 / t) * Q⁻¹ ^ N) * ((-a * q) * Q⁻¹ ^ N)) =
        -a * t * Q ^ (2 * N + 1) := by
    dsimp [S, Q]
    field_simp [ha, hq, ht]
    ring
  unfold entryCauchyEightSourceTerm watsonStandardEightPhiTerm
    entryCauchyEightRawNum entryCauchyEightRawDen
  dsimp only
  rw [hlower₁, hlower₂, hlower₃, hlower₄, hlast, harg]
  apply eightRawQuotient_algebra

/-- Local numerator left after splitting the specialized `8phi7` raw
numerator at `k=N` and moving to `k=N+n`.  It includes the shifted
very-well-poised factor and the residual argument power. -/
noncomputable def entryCauchyEightPositiveNum
    (a q t : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  (1 - a ^ 2 * Q ^ (2 * n)) *
    Upstream.finiteQPoch (a ^ 2 * Q⁻¹ ^ N) Q n *
    Upstream.finiteQPoch (a * q) Q n *
    Upstream.finiteQPoch a Q n *
    Upstream.finiteQPoch (1 / t) Q n *
    Upstream.finiteQPoch (-a * q) Q n *
    Upstream.finiteQPoch (Q⁻¹ ^ N) Q n *
    (-a * t * Q ^ (2 * N + 1)) ^ n

/-- Local denominator tail after the same positive centered split.  The
constant very-well-poised denominator stays in the central raw factor. -/
noncomputable def entryCauchyEightPositiveDen
    (a q t : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
    Upstream.finiteQPoch (a * q) Q n *
    Upstream.finiteQPoch (a * Q) Q n *
    Upstream.finiteQPoch (a ^ 2 * Q * t) Q n *
    Upstream.finiteQPoch (-a * q) Q n *
    Upstream.finiteQPoch (a ^ 2 * Q ^ (N + 1)) Q n

/-- Positive central split of the `8phi7` raw numerator.  The extra factor
`1-a²` clears the ratio between the central and shifted very-well-poised
linear factors; no product is cancelled. -/
theorem entryCauchyEightRawNum_pos_split
    (a q t : ℂ) (N n : ℕ) (hq : q ≠ 0) :
    entryCauchyEightRawNum a q t N (N + n) * (1 - a ^ 2) =
      entryCauchyEightRawNum a q t N N *
        entryCauchyEightPositiveNum a q t N n := by
  let Q : ℂ := q ^ 2
  let S : ℂ := a ^ 2 * Q⁻¹ ^ (2 * N)
  let Z : ℂ := -a * t * Q ^ (2 * N + 1)
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hcancel : Q⁻¹ ^ N * Q ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hQ)]
  have hcancel₂ : Q⁻¹ ^ (2 * N) * Q ^ (2 * N) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ)]
  have hshift₅ : Q⁻¹ ^ (2 * N) * Q ^ N = Q⁻¹ ^ N := by
    rw [show 2 * N = N + N by omega, pow_add, mul_assoc,
      hcancel, mul_one]
  have hshift₀ : S * Q ^ N = a ^ 2 * Q⁻¹ ^ N := by
    dsimp [S]
    rw [mul_assoc, hshift₅]
  have hshift₁ : ((a * q) * Q⁻¹ ^ N) * Q ^ N = a * q := by
    rw [mul_assoc, hcancel, mul_one]
  have hshift₂ : (a * Q⁻¹ ^ N) * Q ^ N = a := by
    rw [mul_assoc, hcancel, mul_one]
  have hshift₃ : ((1 / t) * Q⁻¹ ^ N) * Q ^ N = 1 / t := by
    rw [mul_assoc, hcancel, mul_one]
  have hshift₄ : ((-a * q) * Q⁻¹ ^ N) * Q ^ N = -a * q := by
    rw [mul_assoc, hcancel, mul_one]
  have hvwpN : S * Q ^ (2 * N) = a ^ 2 := by
    dsimp [S]
    rw [mul_assoc, hcancel₂, mul_one]
  have hvwp : S * Q ^ (2 * (N + n)) = a ^ 2 * Q ^ (2 * n) := by
    rw [show 2 * (N + n) = 2 * N + 2 * n by omega, pow_add]
    calc
      S * (Q ^ (2 * N) * Q ^ (2 * n)) =
          (S * Q ^ (2 * N)) * Q ^ (2 * n) := by ring
      _ = a ^ 2 * Q ^ (2 * n) := by rw [hvwpN]
  unfold entryCauchyEightRawNum entryCauchyEightPositiveNum
  dsimp only
  rw [finiteQPoch_add S Q N n,
    finiteQPoch_add ((a * q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add (a * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add ((1 / t) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add ((-a * q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add (Q⁻¹ ^ (2 * N)) Q N n,
    hshift₀, hshift₁, hshift₂, hshift₃, hshift₄, hshift₅,
    hvwp, hvwpN, pow_add]
  dsimp [S, Z, Q]
  ring

/-- Positive central split of the normalized `8phi7` denominator. -/
theorem entryCauchyEightRawDen_pos_split
    (a q t : ℂ) (N n : ℕ) (hq : q ≠ 0) :
    entryCauchyEightRawDen a q t N (N + n) =
      entryCauchyEightRawDen a q t N N *
        entryCauchyEightPositiveDen a q t N n := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hcancel : Q⁻¹ ^ N * Q ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hQ)]
  have h₀ : Q * Q ^ N = Q ^ (N + 1) := by rw [pow_succ']
  have h₁ : ((a * q) * Q⁻¹ ^ N) * Q ^ N = a * q := by
    rw [mul_assoc, hcancel, mul_one]
  have h₂ : ((a * Q) * Q⁻¹ ^ N) * Q ^ N = a * Q := by
    rw [mul_assoc, hcancel, mul_one]
  have h₃ : ((a ^ 2 * Q * t) * Q⁻¹ ^ N) * Q ^ N =
      a ^ 2 * Q * t := by rw [mul_assoc, hcancel, mul_one]
  have h₄ : ((-a * q) * Q⁻¹ ^ N) * Q ^ N = -a * q := by
    rw [mul_assoc, hcancel, mul_one]
  have h₅ : (a ^ 2 * Q) * Q ^ N = a ^ 2 * Q ^ (N + 1) := by
    rw [pow_succ']
    ring
  unfold entryCauchyEightRawDen entryCauchyEightPositiveDen
  dsimp only
  rw [finiteQPoch_add Q Q N n,
    finiteQPoch_add ((a * q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add ((a * Q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add ((a ^ 2 * Q * t) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add ((-a * q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add (a ^ 2 * Q) Q N n,
    h₀, h₁, h₂, h₃, h₄, h₅]
  dsimp [Q]
  ring

/-- Numerator of the positive right deformation multiplied by its finite
Cauchy correction. -/
noncomputable def cauchyRightPositiveNum
    (a q t : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2
  (Upstream.finiteQPoch (-a * Q) Q n * (-a ^ 3) ^ n *
      inverseParameterDeformation Q t n * Q ^ (n ^ 2)) *
    (inverseParameterDeformation Q (Q ^ N / A) n *
      inverseParameterDeformation Q (Q ^ N) n)

/-- Denominator of the same positive right deformation-correction product. -/
noncomputable def cauchyRightPositiveDen
    (a q t : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2
  (Upstream.finiteQPoch (-a) Q n *
      Upstream.finiteQPoch (A * Q * t) Q n) *
    (Q ^ (2 * Nat.choose n 2) *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
      Upstream.finiteQPoch (A * Q ^ (N + 1)) Q n)

/-- Cleared very-well-poised telescope needed by the positive right bridge.
It combines the parameter shifts at `a` and `-a`; no regularity assumption
on either finite product is required. -/
theorem cauchyRightPositive_vwp_cleared
    (a q : ℂ) (n : ℕ) :
    (1 - a ^ 2 * (q ^ 2) ^ (2 * n)) *
        Upstream.finiteQPoch a (q ^ 2) n *
        Upstream.finiteQPoch (-a) (q ^ 2) n =
      (1 - a ^ 2) *
        Upstream.finiteQPoch (a * (q ^ 2)) (q ^ 2) n *
        Upstream.finiteQPoch (-a * (q ^ 2)) (q ^ 2) n := by
  let Q : ℂ := q ^ 2
  have hpos := finiteQPoch_parameter_shift a Q n
  have hneg := finiteQPoch_parameter_shift (-a) Q n
  have hvwp :
      1 - a ^ 2 * Q ^ (2 * n) =
        (1 - a * Q ^ n) * (1 + a * Q ^ n) := by
    rw [show Q ^ (2 * n) = (Q ^ n) ^ 2 by
      rw [Nat.mul_comm 2 n, pow_mul]]
    ring
  have hcenter : 1 - a ^ 2 = (1 - a) * (1 + a) := by ring
  have hneg' :
      (1 + a) * Upstream.finiteQPoch (-a * Q) Q n =
        (1 + a * Q ^ n) * Upstream.finiteQPoch (-a) Q n := by
    simpa only [sub_neg_eq_add, neg_mul] using hneg
  rw [hvwp, hcenter]
  calc
    ((1 - a * (q ^ 2) ^ n) * (1 + a * (q ^ 2) ^ n)) *
          Upstream.finiteQPoch a (q ^ 2) n *
          Upstream.finiteQPoch (-a) (q ^ 2) n =
        ((1 - a * (q ^ 2) ^ n) *
          Upstream.finiteQPoch a (q ^ 2) n) *
        ((1 + a * (q ^ 2) ^ n) *
          Upstream.finiteQPoch (-a) (q ^ 2) n) := by ring
    _ = ((1 - a) * Upstream.finiteQPoch (a * (q ^ 2)) (q ^ 2) n) *
        ((1 + a) * Upstream.finiteQPoch (-a * (q ^ 2)) (q ^ 2) n) := by
      rw [← hpos, ← hneg']
    _ = ((1 - a) * (1 + a)) *
        Upstream.finiteQPoch (a * (q ^ 2)) (q ^ 2) n *
        Upstream.finiteQPoch (-a * (q ^ 2)) (q ^ 2) n := by ring

/-- The positive centered `8phi7` tail is exactly the homogeneous right
deformation times its finite Cauchy correction.  The proof combines the
cleared very-well-poised telescope with the three reciprocal-parameter
deformations.  Its final scalar identity is
`(-a*t*Q^(2N+1))^n Q^(2 choose(n,2)) =
 (-a^3)^n t^n Q^(n^2) (Q^N/a^2)^n (Q^N)^n`.
No finite q-Pochhammer factor is cancelled. -/
theorem cauchyRightPositive_deformation_cleared
    (a q t : ℂ) (N n : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    entryCauchyEightPositiveNum a q t N n *
        cauchyRightPositiveDen a q t N n =
      (1 - a ^ 2) * cauchyRightPositiveNum a q t N n *
        entryCauchyEightPositiveDen a q t N n := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hA : A ≠ 0 := pow_ne_zero 2 ha
  have hQN : Q ^ N ≠ 0 := pow_ne_zero N hQ
  have hQNA : Q ^ N / A ≠ 0 := div_ne_zero hQN hA
  have hDt := finitePoch_inv_mul_pow_eq_deformation Q t ht n
  have hDQN := finitePoch_inv_mul_pow_eq_deformation Q (Q ^ N) hQN n
  have hDQNA := finitePoch_inv_mul_pow_eq_deformation
    Q (Q ^ N / A) hQNA n
  have hInvQN : 1 / Q ^ N = Q⁻¹ ^ N := by rw [one_div, inv_pow]
  rw [hInvQN] at hDQN
  have hInvQNA : 1 / (Q ^ N / A) = A * Q⁻¹ ^ N := by
    calc
      1 / (Q ^ N / A) = A / Q ^ N := by field_simp [hA, hQN]
      _ = A * (Q ^ N)⁻¹ := by rw [div_eq_mul_inv]
      _ = A * Q⁻¹ ^ N := by rw [inv_pow]
  rw [hInvQNA] at hDQNA
  have hvwp := cauchyRightPositive_vwp_cleared a q n
  have hchoose : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n)
  have hchoose' : 2 * Nat.choose n 2 = (n - 1) * n := by
    rw [hchoose, Nat.mul_comm]
  have hscalar :
      (-a * t * Q ^ (2 * N + 1)) ^ n *
          Q ^ (2 * Nat.choose n 2) =
        (-a ^ 3) ^ n * t ^ n * Q ^ (n ^ 2) *
          (Q ^ N / A) ^ n * (Q ^ N) ^ n := by
    by_cases hn : n = 0
    · simp [hn]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hscalarBase :
          (-a * t * Q ^ (2 * N + 1)) * Q ^ (n - 1) =
            (-a ^ 3) * t * Q ^ n * (Q ^ N / A) * Q ^ N := by
        have hexp : 2 * N + 1 + (n - 1) = n + N + N := by omega
        calc
          (-a * t * Q ^ (2 * N + 1)) * Q ^ (n - 1) =
              (-a * t) * Q ^ (2 * N + 1 + (n - 1)) := by
            rw [pow_add]
            ring
          _ = (-a * t) * Q ^ (n + N + N) := by rw [hexp]
          _ = (-a ^ 3) * t * Q ^ n * (Q ^ N / A) * Q ^ N := by
            dsimp [A]
            field_simp [ha]
            rw [pow_add, pow_add]
            ring
      calc
        (-a * t * Q ^ (2 * N + 1)) ^ n *
              Q ^ (2 * Nat.choose n 2) =
            ((-a * t * Q ^ (2 * N + 1)) * Q ^ (n - 1)) ^ n := by
          rw [hchoose']
          symm
          rw [mul_pow, pow_mul]
        _ = ((-a ^ 3) * t * Q ^ n * (Q ^ N / A) * Q ^ N) ^ n := by
          rw [hscalarBase]
        _ = (-a ^ 3) ^ n * t ^ n * Q ^ (n ^ 2) *
              (Q ^ N / A) ^ n * (Q ^ N) ^ n := by
          simp only [mul_pow]
          rw [show (Q ^ n) ^ n = Q ^ (n ^ 2) by
            rw [← pow_mul, pow_two]]
  unfold entryCauchyEightPositiveNum entryCauchyEightPositiveDen
    cauchyRightPositiveNum cauchyRightPositiveDen
  dsimp only
  rw [← hDt, ← hDQN, ← hDQNA]
  let C : ℂ :=
    Upstream.finiteQPoch (A * Q * t) Q n *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
      Upstream.finiteQPoch (A * Q ^ (N + 1)) Q n *
      Upstream.finiteQPoch (a * q) Q n *
      Upstream.finiteQPoch (-a * q) Q n
  let R : ℂ :=
    Upstream.finiteQPoch (A * Q⁻¹ ^ N) Q n *
      Upstream.finiteQPoch (1 / t) Q n *
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q n *
      (-a * t * Q ^ (2 * N + 1)) ^ n *
      Q ^ (2 * Nat.choose n 2)
  let D : ℂ :=
    C * (1 - a ^ 2) *
      Upstream.finiteQPoch (a * Q) Q n *
      Upstream.finiteQPoch (-a * Q) Q n *
      Upstream.finiteQPoch (A * Q⁻¹ ^ N) Q n *
      Upstream.finiteQPoch (1 / t) Q n *
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q n
  calc
    _ = C *
        ((1 - a ^ 2 * Q ^ (2 * n)) *
          Upstream.finiteQPoch a Q n *
          Upstream.finiteQPoch (-a) Q n) * R := by
      dsimp [C, R, A, Q]
      ring
    _ = C *
        ((1 - a ^ 2) * Upstream.finiteQPoch (a * Q) Q n *
          Upstream.finiteQPoch (-a * Q) Q n) * R := by
      rw [hvwp]
    _ = C * (1 - a ^ 2) *
        Upstream.finiteQPoch (a * Q) Q n *
        Upstream.finiteQPoch (-a * Q) Q n *
        ((-a ^ 3) ^ n * t ^ n * Q ^ (n ^ 2) *
          (Q ^ N / A) ^ n * (Q ^ N) ^ n) *
        Upstream.finiteQPoch (A * Q⁻¹ ^ N) Q n *
        Upstream.finiteQPoch (1 / t) Q n *
        Upstream.finiteQPoch (Q⁻¹ ^ N) Q n := by
      dsimp [R]
      calc
        _ = D * ((-a * t * Q ^ (2 * N + 1)) ^ n *
            Q ^ (2 * Nat.choose n 2)) := by
          dsimp [D]
          ring
        _ = D * ((-a ^ 3) ^ n * t ^ n * Q ^ (n ^ 2) *
            (Q ^ N / A) ^ n * (Q ^ N) ^ n) := by
          rw [hscalar]
        _ = _ := by
          dsimp [D]
          ring
    _ = _ := by
      dsimp [C, A, Q]
      ring

/-- Complete positive centered bridge for the square-root-free `8phi7`
coefficient.  The factor `1-a²` is retained on both sides because the
central very-well-poised split is singular when `a²=1`; cancelling it would
silently restrict the polynomial identity to a regular locus. -/
theorem entryCauchyEight_positive_cleared
    (a q t : ℂ) (N n : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    entryCauchyEightRawNum a q t N (N + n) * (1 - a ^ 2) *
        entryCauchyEightRawDen a q t N N *
        cauchyRightPositiveDen a q t N n =
      entryCauchyEightRawNum a q t N N * (1 - a ^ 2) *
        cauchyRightPositiveNum a q t N n *
        entryCauchyEightRawDen a q t N (N + n) := by
  have hnum := entryCauchyEightRawNum_pos_split a q t N n hq
  have hden := entryCauchyEightRawDen_pos_split a q t N n hq
  have hlocal := cauchyRightPositive_deformation_cleared
    a q t N n ha hq ht
  rw [hnum, hden]
  calc
    _ = entryCauchyEightRawNum a q t N N *
          entryCauchyEightRawDen a q t N N *
          (entryCauchyEightPositiveNum a q t N n *
            cauchyRightPositiveDen a q t N n) := by
      ring
    _ = entryCauchyEightRawNum a q t N N *
          entryCauchyEightRawDen a q t N N *
          ((1 - a ^ 2) * cauchyRightPositiveNum a q t N n *
            entryCauchyEightPositiveDen a q t N n) := by
      rw [hlocal]
    _ = _ := by
      ring

/-- The specialized conventional `4phi3` term before recentering.  Keeping
the natural index explicit makes the central split at `k=N` reusable for
both positive and negative centered blocks. -/
noncomputable def entryCauchyFourSourceTerm
    (a q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  watsonStandardFourPhiTerm
    (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
    ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
    ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) k

/-- Numerator of the specialized `4phi3` coefficient after its scalar
parameters are normalized, but before the Cauchy split at `N`. -/
noncomputable def entryCauchyFourRawNum
    (a q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q⁻¹ ^ (2 * N)) Q k *
    Upstream.finiteQPoch ((1 / t) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch q Q k * Q ^ k

/-- Denominator of the same normalized specialized `4phi3` coefficient.
It is kept separate so the Cauchy split can be proved without cancelling a
central finite product. -/
noncomputable def entryCauchyFourRawDen
    (a q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch Q Q k *
    Upstream.finiteQPoch ((a * q) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ N) Q k *
    Upstream.finiteQPoch ((-q / (a * t)) * Q⁻¹ ^ (2 * N)) Q k

/-- The positive centered `4psi4` numerator after the central length-`N`
prefix is split off. -/
noncomputable def cauchyLeftPositiveNum
    (a q t : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (1 / t) Q n *
    Upstream.finiteQPoch (-a * q) Q n *
    Upstream.finiteQPoch (q * Q ^ N) Q n *
    Upstream.finiteQPoch (Q⁻¹ ^ N) Q n * Q ^ n

/-- The positive centered `4psi4` denominator after the central prefix is
split off. -/
noncomputable def cauchyLeftPositiveDen
    (a q t : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (a * q) Q n *
    Upstream.finiteQPoch (a * Q) Q n *
    Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
    Upstream.finiteQPoch (-q / (a * t * Q ^ N)) Q n

/-- The four numerator tails removed when a centered index moves from `0`
to `-m`.  The final factor `Q^m` is the corresponding loss from the
hypergeometric argument. -/
noncomputable def entryCauchyFourNegativeTailNum
    (a q t : ℂ) (N m : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q⁻¹ ^ (N + m)) Q m *
    Upstream.finiteQPoch ((1 / t) * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch (q * Q ^ (N - m)) Q m * Q ^ m

/-- The four denominator tails removed by the same negative centered
shift.  They will be reversed, rather than cancelled, in the Cauchy bridge. -/
noncomputable def entryCauchyFourNegativeTailDen
    (a q t : ℂ) (N m : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q ^ (N - m + 1)) Q m *
    Upstream.finiteQPoch ((a * q) * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ m) Q m *
    Upstream.finiteQPoch
      ((-q / (a * t)) * Q⁻¹ ^ (N + m)) Q m

/-- Numerator of the negative left deformation multiplied by its finite
Cauchy correction, still in homogeneous polynomial coordinates. -/
noncomputable def cauchyLeftNegativeNum
    (a q t : ℂ) (N m : ℕ) : ℂ :=
  let Q := q ^ 2
  (Upstream.finiteQPoch (1 / a) Q m *
      Upstream.finiteQPoch (q / a) Q m * q ^ m) *
    (Upstream.finiteQPoch (-a * t * q * Q ^ N) Q m *
      inverseParameterDeformation Q (Q ^ N) m)

/-- Denominator of the same negative deformation-correction product. -/
noncomputable def cauchyLeftNegativeDen
    (a q t : ℂ) (N m : ℕ) : ℂ :=
  let Q := q ^ 2
  (Upstream.finiteQPoch (Q * t) Q m *
      Upstream.finiteQPoch (-q / a) Q m) *
    (Upstream.finiteQPoch (Q ^ (N + 1)) Q m *
      inverseParameterDeformation Q (Q ^ N / q) m)

/-- Scalar normalization of the specialized conventional term.  All field
division is confined to four parameter identities; the finite products stay
opaque throughout. -/
theorem entryCauchyFourSourceTerm_eq_raw
    (a q t : ℂ) (N k : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    entryCauchyFourSourceTerm a q t N k =
      entryCauchyFourRawNum a q t N k /
        entryCauchyFourRawDen a q t N k := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hupper :
      (A * Q⁻¹ ^ (2 * N)) * Q /
          (((a * q) * Q⁻¹ ^ N) * (a * Q⁻¹ ^ N)) = q := by
    dsimp [A, Q]
    field_simp [ha, hq]
    ring
  have hlower₁ :
      (A * Q⁻¹ ^ (2 * N)) * Q /
          ((a * q) * Q⁻¹ ^ N) = (a * q) * Q⁻¹ ^ N := by
    dsimp [A, Q]
    field_simp [ha, hq]
    ring
  have hlower₂ :
      (A * Q⁻¹ ^ (2 * N)) * Q /
          (a * Q⁻¹ ^ N) = (a * Q) * Q⁻¹ ^ N := by
    dsimp [A, Q]
    field_simp [ha, hq]
    ring
  have hlower₃ :
      (((1 / t) * Q⁻¹ ^ N) * ((-a * q) * Q⁻¹ ^ N) *
          Q⁻¹ ^ (2 * N)) /
          (A * Q⁻¹ ^ (2 * N)) =
        (-q / (a * t)) * Q⁻¹ ^ (2 * N) := by
    dsimp [A, Q]
    field_simp [ha, hq, ht]
    ring
  unfold entryCauchyFourSourceTerm watsonStandardFourPhiTerm
    entryCauchyFourRawNum entryCauchyFourRawDen
  dsimp only
  rw [hupper, hlower₁, hlower₂, hlower₃]
  rw [div_mul_eq_mul_div]
  simp only [RNotesQseries.qPoch_q_eq_qPochhammer]
  dsimp [Q]

/-- Splitting the normalized numerator at the central index `N` produces
the positive centered numerator.  This is a direct application of the
finite q-Pochhammer addition law to each of its four factors. -/
theorem entryCauchyFourRawNum_pos_split
    (a q t : ℂ) (N n : ℕ) (hq : q ≠ 0) :
    entryCauchyFourRawNum a q t N (N + n) =
      entryCauchyFourRawNum a q t N N *
        cauchyLeftPositiveNum a q t N n := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hcancel : Q⁻¹ ^ N * Q ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hQ)]
  have hshift₀ : Q⁻¹ ^ (2 * N) * Q ^ N = Q⁻¹ ^ N := by
    rw [show 2 * N = N + N by omega, pow_add, mul_assoc, hcancel, mul_one]
  have hshift₁ : ((1 / t) * Q⁻¹ ^ N) * Q ^ N = 1 / t := by
    rw [mul_assoc, hcancel, mul_one]
  have hshift₂ : ((-a * q) * Q⁻¹ ^ N) * Q ^ N = -a * q := by
    rw [mul_assoc, hcancel, mul_one]
  unfold entryCauchyFourRawNum cauchyLeftPositiveNum
  dsimp only
  rw [finiteQPoch_add (Q⁻¹ ^ (2 * N)) Q N n,
    finiteQPoch_add ((1 / t) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add ((-a * q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add q Q N n, pow_add,
    hshift₀, hshift₁, hshift₂]
  ring

/-- Splitting the normalized denominator at `N` produces the positive
centered denominator, again without cancelling the central prefix. -/
theorem entryCauchyFourRawDen_pos_split
    (a q t : ℂ) (N n : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    entryCauchyFourRawDen a q t N (N + n) =
      entryCauchyFourRawDen a q t N N *
        cauchyLeftPositiveDen a q t N n := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hcancel : Q⁻¹ ^ N * Q ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hQ)]
  have hshiftQ : Q * Q ^ N = Q ^ (N + 1) := by rw [pow_succ']
  have hshift₁ : ((a * q) * Q⁻¹ ^ N) * Q ^ N = a * q := by
    rw [mul_assoc, hcancel, mul_one]
  have hshift₂ : ((a * Q) * Q⁻¹ ^ N) * Q ^ N = a * Q := by
    rw [mul_assoc, hcancel, mul_one]
  have hshift₃ :
      ((-q / (a * t)) * Q⁻¹ ^ (2 * N)) * Q ^ N =
        -q / (a * t * Q ^ N) := by
    field_simp [ha, hq, ht, hQ]
    rw [← pow_mul, Nat.mul_comm N 2, one_div, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ)]
  unfold entryCauchyFourRawDen cauchyLeftPositiveDen
  dsimp only
  rw [finiteQPoch_add Q Q N n,
    finiteQPoch_add ((a * q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add ((a * Q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add ((-q / (a * t)) * Q⁻¹ ^ (2 * N)) Q N n,
    hshiftQ, hshift₁, hshift₂, hshift₃]
  ring

/-- Splitting each numerator product backwards from the central index gives
the coefficient at `N-m` times its four removed tails. -/
theorem entryCauchyFourRawNum_neg_split
    (a q t : ℂ) (N m : ℕ) (hm : m ≤ N) (hq : q ≠ 0) :
    entryCauchyFourRawNum a q t N N =
      entryCauchyFourRawNum a q t N (N - m) *
        entryCauchyFourNegativeTailNum a q t N m := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hN : N - m + m = N := Nat.sub_add_cancel hm
  have hcancel : Q⁻¹ ^ (N - m) * Q ^ (N - m) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (N - m) hQ)]
  have hbase : Q⁻¹ ^ N * Q ^ (N - m) = Q⁻¹ ^ m := by
    have hpowN : Q ^ N = Q ^ m * Q ^ (N - m) := by
      rw [← pow_add]
      congr 1
      omega
    rw [inv_pow, inv_pow, hpowN]
    field_simp [hQ]
  have hpow : Q ^ N = Q ^ (N - m) * Q ^ m := by
    rw [← pow_add, hN]
  have hshift₀ : Q⁻¹ ^ (2 * N) * Q ^ (N - m) =
      Q⁻¹ ^ (N + m) := by
    rw [show 2 * N = (N + m) + (N - m) by omega, pow_add,
      mul_assoc, hcancel, mul_one]
  have hshift₁ : ((1 / t) * Q⁻¹ ^ N) * Q ^ (N - m) =
      (1 / t) * Q⁻¹ ^ m := by
    rw [mul_assoc, hbase]
  have hshift₂ : ((-a * q) * Q⁻¹ ^ N) * Q ^ (N - m) =
      (-a * q) * Q⁻¹ ^ m := by
    rw [mul_assoc, hbase]
  have hp₀ := finiteQPoch_add (Q⁻¹ ^ (2 * N)) Q (N - m) m
  have hp₁ := finiteQPoch_add ((1 / t) * Q⁻¹ ^ N) Q (N - m) m
  have hp₂ := finiteQPoch_add ((-a * q) * Q⁻¹ ^ N) Q (N - m) m
  have hp₃ := finiteQPoch_add q Q (N - m) m
  rw [hN] at hp₀ hp₁ hp₂ hp₃
  unfold entryCauchyFourRawNum entryCauchyFourNegativeTailNum
  dsimp only
  rw [hp₀, hp₁, hp₂, hp₃, hshift₀, hshift₁, hshift₂, hpow]
  dsimp [Q]
  ring

/-- The denominator has the analogous backward central split. -/
theorem entryCauchyFourRawDen_neg_split
    (a q t : ℂ) (N m : ℕ) (hm : m ≤ N) (hq : q ≠ 0) :
    entryCauchyFourRawDen a q t N N =
      entryCauchyFourRawDen a q t N (N - m) *
        entryCauchyFourNegativeTailDen a q t N m := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hN : N - m + m = N := Nat.sub_add_cancel hm
  have hcancel : Q⁻¹ ^ (N - m) * Q ^ (N - m) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (N - m) hQ)]
  have hbase : Q⁻¹ ^ N * Q ^ (N - m) = Q⁻¹ ^ m := by
    have hpowN : Q ^ N = Q ^ m * Q ^ (N - m) := by
      rw [← pow_add]
      congr 1
      omega
    rw [inv_pow, inv_pow, hpowN]
    field_simp [hQ]
  have hshiftQ : Q * Q ^ (N - m) = Q ^ (N - m + 1) := by
    rw [pow_succ']
  have hshift₁ : ((a * q) * Q⁻¹ ^ N) * Q ^ (N - m) =
      (a * q) * Q⁻¹ ^ m := by
    rw [mul_assoc, hbase]
  have hshift₂ : ((a * Q) * Q⁻¹ ^ N) * Q ^ (N - m) =
      (a * Q) * Q⁻¹ ^ m := by
    rw [mul_assoc, hbase]
  have hshift₃ :
      ((-q / (a * t)) * Q⁻¹ ^ (2 * N)) * Q ^ (N - m) =
        (-q / (a * t)) * Q⁻¹ ^ (N + m) := by
    rw [show 2 * N = (N + m) + (N - m) by omega, pow_add,
      show ((-q / (a * t)) *
          (Q⁻¹ ^ (N + m) * Q⁻¹ ^ (N - m))) * Q ^ (N - m) =
        (-q / (a * t)) * Q⁻¹ ^ (N + m) *
          (Q⁻¹ ^ (N - m) * Q ^ (N - m)) by ring,
      hcancel, mul_one]
  have hp₀ := finiteQPoch_add Q Q (N - m) m
  have hp₁ := finiteQPoch_add ((a * q) * Q⁻¹ ^ N) Q (N - m) m
  have hp₂ := finiteQPoch_add ((a * Q) * Q⁻¹ ^ N) Q (N - m) m
  have hp₃ := finiteQPoch_add
    ((-q / (a * t)) * Q⁻¹ ^ (2 * N)) Q (N - m) m
  rw [hN] at hp₀ hp₁ hp₂ hp₃
  unfold entryCauchyFourRawDen entryCauchyFourNegativeTailDen
  dsimp only
  rw [hp₀, hp₁, hp₂, hp₃, hshiftQ, hshift₁, hshift₂, hshift₃]
  dsimp [Q]
  ring

/-- Reversing all eight removed tails identifies their quotient with the
negative left deformation and its Cauchy correction.  The equality is
cross-multiplied, so no tail or correction factor is assumed nonzero. -/
theorem cauchyLeftNegative_tail_cleared
    (a q t : ℂ) (N m : ℕ) (hm : m ≤ N)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    entryCauchyFourNegativeTailDen a q t N m *
        cauchyLeftNegativeDen a q t N m =
      cauchyLeftNegativeNum a q t N m *
        entryCauchyFourNegativeTailNum a q t N m := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hQN : Q ^ N ≠ 0 := pow_ne_zero N hQ
  have hQNq : Q ^ N / q ≠ 0 := div_ne_zero hQN hq
  have hDQN := finitePoch_inv_mul_pow_eq_deformation Q (Q ^ N) hQN m
  have hInvQN : 1 / Q ^ N = Q⁻¹ ^ N := by rw [one_div, inv_pow]
  rw [hInvQN] at hDQN
  have hDQNq := finitePoch_inv_mul_pow_eq_deformation Q
    (Q ^ N / q) hQNq m
  have hInvQNq : 1 / (Q ^ N / q) = q * Q⁻¹ ^ N := by
    calc
      1 / (Q ^ N / q) = q / Q ^ N := by field_simp [hq, hQ]
      _ = q * (Q ^ N)⁻¹ := by rw [div_eq_mul_inv]
      _ = q * Q⁻¹ ^ N := by rw [inv_pow]
  rw [hInvQNq] at hDQNq
  have hpowSub : Q ^ (N - m) = Q ^ N * Q⁻¹ ^ m := by
    rw [inv_pow]
    field_simp [hQ]
    rw [← pow_add]
    congr 1
    omega
  have hn₀ : Q⁻¹ ^ (N + m) = Q⁻¹ ^ N * Q⁻¹ ^ m := by
    rw [pow_add]
  have hn₃ : q * Q ^ (N - m) = (q * Q ^ N) * Q⁻¹ ^ m := by
    rw [hpowSub]
    ring
  have hd₀ : Q ^ (N - m + 1) = Q ^ (N + 1) * Q⁻¹ ^ m := by
    rw [show N - m + 1 = (N - m) + 1 by omega, pow_add,
      hpowSub]
    calc
      Q ^ N * Q⁻¹ ^ m * Q ^ 1 =
          (Q ^ N * Q) * Q⁻¹ ^ m := by rw [pow_one]; ring
      _ = Q ^ (N + 1) * Q⁻¹ ^ m := by rw [pow_succ]
  have hd₃ :
      (-q / (a * t)) * Q⁻¹ ^ (N + m) =
        ((-q / (a * t)) * Q⁻¹ ^ N) * Q⁻¹ ^ m := by
    rw [hn₀]
    ring
  have hx₀ : Q⁻¹ ^ N ≠ 0 := pow_ne_zero N (inv_ne_zero hQ)
  have hx₁ : 1 / t ≠ 0 := one_div_ne_zero ht
  have hx₂ : -a * q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) hq
  have hx₃ : q * Q ^ N ≠ 0 := mul_ne_zero hq hQN
  have hy₀ : Q ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hQ
  have hy₁ : a * q ≠ 0 := mul_ne_zero ha hq
  have hy₂ : a * Q ≠ 0 := mul_ne_zero ha hQ
  have hy₃ : (-q / (a * t)) * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero
      (div_ne_zero (neg_ne_zero.mpr hq) (mul_ne_zero ha ht)) hx₀
  have hrn₀ : Q / (Q⁻¹ ^ N) = Q ^ (N + 1) := by
    rw [inv_pow]
    field_simp [hQ]
    rw [pow_succ']
  have hrn₁ : Q / (1 / t) = Q * t := by field_simp [ht]
  have hrn₂ : Q / (-a * q) = -q / a := by
    dsimp [Q]
    field_simp [ha, hq]
  have hrn₃ : Q / (q * Q ^ N) = q * Q⁻¹ ^ N := by
    dsimp [Q]
    rw [inv_pow]
    field_simp [hq]
  have hrd₀ : Q / Q ^ (N + 1) = Q⁻¹ ^ N := by
    rw [inv_pow]
    field_simp [hQ]
    rw [pow_succ']
  have hrd₁ : Q / (a * q) = q / a := by
    dsimp [Q]
    field_simp [ha, hq]
  have hrd₂ : Q / (a * Q) = 1 / a := by field_simp [ha, hQ]
  have hrd₃ : Q / ((-q / (a * t)) * Q⁻¹ ^ N) =
      -a * t * q * Q ^ N := by
    dsimp [Q]
    rw [inv_pow]
    field_simp [ha, hq, ht]
  unfold entryCauchyFourNegativeTailNum
    entryCauchyFourNegativeTailDen cauchyLeftNegativeNum
    cauchyLeftNegativeDen
  dsimp only
  rw [← hDQN, ← hDQNq, hd₃, hd₀, hn₃, hn₀]
  rw [finiteQPoch_reverse (Q⁻¹ ^ N) Q hx₀ hQ m,
    finiteQPoch_reverse (1 / t) Q hx₁ hQ m,
    finiteQPoch_reverse (-a * q) Q hx₂ hQ m,
    finiteQPoch_reverse (q * Q ^ N) Q hx₃ hQ m,
    finiteQPoch_reverse (Q ^ (N + 1)) Q hy₀ hQ m,
    finiteQPoch_reverse (a * q) Q hy₁ hQ m,
    finiteQPoch_reverse (a * Q) Q hy₂ hQ m,
    finiteQPoch_reverse
      ((-q / (a * t)) * Q⁻¹ ^ N) Q hy₃ hQ m]
  rw [hrn₀, hrn₁, hrn₂, hrn₃, hrd₀, hrd₁, hrd₂, hrd₃]
  have hscalarBase :
      (-Q ^ (N + 1)) * (-(a * q)) * (-(a * Q)) *
            (-(-q / (a * t) * Q⁻¹ ^ N)) * (Q ^ N / q) =
        q * Q ^ N * (-Q⁻¹ ^ N) * (-(1 / t)) *
            (-(-a * q)) * (-(q * Q ^ N)) * Q := by
    dsimp [Q]
    field_simp [ha, hq, ht]
    ring
  have hscalar :
      (-Q ^ (N + 1)) ^ m * (-(a * q)) ^ m * (-(a * Q)) ^ m *
            (-(-q / (a * t) * Q⁻¹ ^ N)) ^ m * (Q ^ N / q) ^ m =
        q ^ m * (Q ^ N) ^ m * (-Q⁻¹ ^ N) ^ m * (-(1 / t)) ^ m *
            (-(-a * q)) ^ m * (-(q * Q ^ N)) ^ m * Q ^ m := by
    simpa only [mul_pow] using congrArg (fun z : ℂ => z ^ m) hscalarBase
  let T : ℂ := Q⁻¹ ^ (m * (m + 1) / 2)
  let C : ℂ :=
    Upstream.finiteQPoch (Q⁻¹ ^ N) Q m *
      Upstream.finiteQPoch (q / a) Q m *
      Upstream.finiteQPoch (1 / a) Q m *
      Upstream.finiteQPoch (-a * t * q * Q ^ N) Q m *
      Upstream.finiteQPoch (Q * t) Q m *
      Upstream.finiteQPoch (-q / a) Q m *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q m *
      Upstream.finiteQPoch (q * Q⁻¹ ^ N) Q m * T ^ 4
  calc
    _ = C *
        ((-Q ^ (N + 1)) ^ m * (-(a * q)) ^ m * (-(a * Q)) ^ m *
          (-(-q / (a * t) * Q⁻¹ ^ N)) ^ m * (Q ^ N / q) ^ m) := by
      dsimp [C, T]
      ring
    _ = C *
        (q ^ m * (Q ^ N) ^ m * (-Q⁻¹ ^ N) ^ m * (-(1 / t)) ^ m *
          (-(-a * q)) ^ m * (-(q * Q ^ N)) ^ m * Q ^ m) := by
      rw [hscalar]
    _ = _ := by
      dsimp [C, T]
      ring

/-- At a strict negative centered index, the natural coordinate used by the
conventional terminating term is exactly `N-1-r`. -/
theorem centeredWatsonFourPhiTerm_negSucc_eq_entry
    (a q t : ℂ) (N r : ℕ) (hr : r < N) :
    centeredWatsonFourPhiTerm a q t N (Int.negSucc r) =
      entryCauchyFourSourceTerm a q t N (N - 1 - r) := by
  have hidx : Int.toNat ((N : ℤ) + Int.negSucc r) = N - 1 - r := by
    rw [Int.negSucc_eq]
    omega
  unfold centeredWatsonFourPhiTerm entryCauchyFourSourceTerm
  dsimp only
  rw [hidx]

/-- Complete denominator-free bridge for the strict negative `4phi3`
block.  The central numerator and denominator are retained as global
spectators, and the local factor is exactly the negative deformation times
its finite Cauchy correction. -/
theorem entryCauchyFour_negative_cleared
    (a q t : ℂ) (N m : ℕ) (hm : m ≤ N)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    entryCauchyFourRawNum a q t N (N - m) *
        entryCauchyFourRawDen a q t N N *
        cauchyLeftNegativeDen a q t N m =
      entryCauchyFourRawNum a q t N N *
        cauchyLeftNegativeNum a q t N m *
        entryCauchyFourRawDen a q t N (N - m) := by
  have hnum := entryCauchyFourRawNum_neg_split a q t N m hm hq
  have hden := entryCauchyFourRawDen_neg_split a q t N m hm hq
  have hlocal := cauchyLeftNegative_tail_cleared
    a q t N m hm ha hq ht
  rw [hnum, hden]
  calc
    _ = entryCauchyFourRawNum a q t N (N - m) *
          entryCauchyFourRawDen a q t N (N - m) *
          (entryCauchyFourNegativeTailDen a q t N m *
            cauchyLeftNegativeDen a q t N m) := by
      ring
    _ = entryCauchyFourRawNum a q t N (N - m) *
          entryCauchyFourRawDen a q t N (N - m) *
          (cauchyLeftNegativeNum a q t N m *
            entryCauchyFourNegativeTailNum a q t N m) := by
      rw [hlocal]
    _ = _ := by
      ring

/-- Source-index form of the preceding cleared theorem.  Here `r<N`
expresses the centered index `Int.negSucc r`, whose reversal length is
`m=r+1`. -/
theorem entryCauchyFour_negSucc_cleared
    (a q t : ℂ) (N r : ℕ) (hr : r < N)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    entryCauchyFourRawNum a q t N (N - 1 - r) *
        entryCauchyFourRawDen a q t N N *
        cauchyLeftNegativeDen a q t N (r + 1) =
      entryCauchyFourRawNum a q t N N *
        cauchyLeftNegativeNum a q t N (r + 1) *
        entryCauchyFourRawDen a q t N (N - 1 - r) := by
  have hm : r + 1 ≤ N := by omega
  have hk : N - (r + 1) = N - 1 - r := by omega
  simpa only [hk] using
    entryCauchyFour_negative_cleared a q t N (r + 1) hm ha hq ht

/-- Denominator-free identification of the positive centered `4psi4` block
with the homogeneous left deformation and its finite Cauchy correction.
Only scalar reciprocals are normalized; no finite q-Pochhammer product is
assumed nonzero or cancelled. -/
theorem cauchyLeftPositive_deformation_cleared
    (a q t : ℂ) (N n : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    let Q := q ^ 2
    cauchyLeftPositiveNum a q t N n *
        (Upstream.finiteQPoch (a * q) q (2 * n) *
          (Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
            inverseParameterDeformation Q (-a * t * Q ^ N / q) n)) =
      (((-a * q) ^ n * inverseParameterDeformation Q t n *
          Upstream.finiteQPoch (-a * q) Q n) *
        (Upstream.finiteQPoch (q * Q ^ N) Q n *
          inverseParameterDeformation Q (Q ^ N) n)) *
        cauchyLeftPositiveDen a q t N n := by
  let Q : ℂ := q ^ 2
  let s : ℂ := -a * t * Q ^ N / q
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hs : s ≠ 0 := by
    dsimp [s]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) ht)
        (pow_ne_zero N hQ)) hq
  have hDt := finitePoch_inv_mul_pow_eq_deformation Q t ht n
  have hDQN := finitePoch_inv_mul_pow_eq_deformation
    Q (Q ^ N) (pow_ne_zero N hQ) n
  have hQNinv : 1 / Q ^ N = Q⁻¹ ^ N := by rw [one_div, inv_pow]
  rw [hQNinv] at hDQN
  have hDs := finitePoch_inv_mul_pow_eq_deformation Q s hs n
  have hsInv : 1 / s = -q / (a * t * Q ^ N) := by
    dsimp [s]
    field_simp [ha, hq, ht, hQ]
  rw [hsInv] at hDs
  have heven := Chapter01.Entry_1_7_2.finiteQPoch_even_odd (a * q) q n
  have hodd : (a * q) * q = a * Q := by
    dsimp [Q]
    ring
  rw [hodd] at heven
  have hscalar₀ : (-a * q) * t * Q ^ N = Q * s := by
    dsimp [s, Q]
    field_simp [hq]
  have hscalar :
      (-a * q) ^ n * t ^ n * (Q ^ N) ^ n = Q ^ n * s ^ n := by
    calc
      (-a * q) ^ n * t ^ n * (Q ^ N) ^ n =
          (((-a * q) * t) * Q ^ N) ^ n := by
        simp only [mul_pow]
      _ = (Q * s) ^ n := by rw [hscalar₀]
      _ = Q ^ n * s ^ n := by rw [mul_pow]
  dsimp only
  unfold cauchyLeftPositiveNum cauchyLeftPositiveDen
  dsimp only
  rw [heven, ← hDt, ← hDQN, ← hDs]
  let C : ℂ :=
    Upstream.finiteQPoch (1 / t) Q n *
      Upstream.finiteQPoch (-a * q) Q n *
      Upstream.finiteQPoch (q * Q ^ N) Q n *
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q n *
      Upstream.finiteQPoch (a * q) Q n *
      Upstream.finiteQPoch (a * Q) Q n *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
      Upstream.finiteQPoch (-q / (a * t * Q ^ N)) Q n
  calc
    _ = C * (Q ^ n * s ^ n) := by
      dsimp [C, Q]
      ring
    _ = C * ((-a * q) ^ n * t ^ n * (Q ^ N) ^ n) := by
      exact congrArg (fun z : ℂ => C * z) hscalar.symm
    _ = _ := by
      dsimp [C, Q]
      ring

/-- The positive centered source coefficient, before division, is the
central coefficient times the homogeneous left core and its Cauchy
correction.  The central numerator and denominator remain as spectator
factors, so this statement is valid even when either vanishes. -/
theorem entryCauchyFour_positive_cleared
    (a q t : ℂ) (N n : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0) :
    let Q := q ^ 2
    entryCauchyFourRawNum a q t N (N + n) *
        entryCauchyFourRawDen a q t N N *
        (Upstream.finiteQPoch (a * q) q (2 * n) *
          (Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
            inverseParameterDeformation Q (-a * t * Q ^ N / q) n)) =
      entryCauchyFourRawNum a q t N N *
        (((-a * q) ^ n * inverseParameterDeformation Q t n *
            Upstream.finiteQPoch (-a * q) Q n) *
          (Upstream.finiteQPoch (q * Q ^ N) Q n *
            inverseParameterDeformation Q (Q ^ N) n)) *
        entryCauchyFourRawDen a q t N (N + n) := by
  have hnum := entryCauchyFourRawNum_pos_split a q t N n hq
  have hden := entryCauchyFourRawDen_pos_split a q t N n ha hq ht
  have hcenter := cauchyLeftPositive_deformation_cleared
    a q t N n ha hq ht
  dsimp only at hcenter ⊢
  rw [hnum, hden]
  calc
    _ = entryCauchyFourRawNum a q t N N *
          entryCauchyFourRawDen a q t N N *
          (cauchyLeftPositiveNum a q t N n *
            (Upstream.finiteQPoch (a * q) q (2 * n) *
              (Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n *
                inverseParameterDeformation (q ^ 2)
                  (-a * t * (q ^ 2) ^ N / q) n))) := by
      ring
    _ = entryCauchyFourRawNum a q t N N *
          entryCauchyFourRawDen a q t N N *
          ((((-a * q) ^ n * inverseParameterDeformation (q ^ 2) t n *
              Upstream.finiteQPoch (-a * q) (q ^ 2) n) *
            (Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) n *
              inverseParameterDeformation (q ^ 2) ((q ^ 2) ^ N) n)) *
            cauchyLeftPositiveDen a q t N n) := by
      rw [hcenter]
    _ = _ := by
      ring

/-- The compact endpoint regularity package specializes the conventional
terminating Watson identity exactly at the parameters needed for Entry
3.4.1.  This theorem is used only away from `t=0`; the later homogeneous
polynomial endpoint removes the reciprocal parameter. -/
theorem finiteWatsonSpecializedIdentity (a q t : ℂ) (N : ℕ)
    (hreg : let Q := q ^ 2
      WatsonFiniteRegular
        (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
        ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
        ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N)) :
    let Q := q ^ 2
    (∑ k ∈ Finset.range (2 * N + 1),
        watsonStandardEightPhiTerm
          (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
          ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
          ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) k) =
      watsonStandardPrefactor
          (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
          ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) *
        ∑ k ∈ Finset.range (2 * N + 1),
          watsonStandardFourPhiTerm
            (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
            ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
            ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) k := by
  dsimp only
  exact finiteWatsonStandardIdentity_of_regular
    (a ^ 2 * (q ^ 2)⁻¹ ^ (2 * N)) (q ^ 2)
    ((a * q) * (q ^ 2)⁻¹ ^ N) (a * (q ^ 2)⁻¹ ^ N)
    ((1 / t) * (q ^ 2)⁻¹ ^ N) ((-a * q) * (q ^ 2)⁻¹ ^ N)
    (2 * N) hreg

/-- Cauchy recentering of the specialized conventional `4phi3` sum. -/
theorem centeredWatsonFourPhiSum (a q t : ℂ) (N : ℕ) :
    let Q := q ^ 2
    (∑ k ∈ Finset.range (2 * N + 1),
        watsonStandardFourPhiTerm
          (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
          ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
          ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) k) =
      (∑ n ∈ Finset.range (N + 1),
        centeredWatsonFourPhiTerm a q t N (n : ℤ)) +
      ∑ m ∈ Finset.range N,
        centeredWatsonFourPhiTerm a q t N (Int.negSucc m) := by
  dsimp only
  rw [← centeredRangeSum (centeredWatsonFourPhiTerm a q t N) N]
  apply Finset.sum_congr rfl
  intro k hk
  unfold centeredWatsonFourPhiTerm
  congr 2
  have hklt : k < 2 * N + 1 := Finset.mem_range.mp hk
  omega

/-- Cauchy recentering of the specialized conventional square-root-free
`8phi7` sum. -/
theorem centeredWatsonEightPhiSum (a q t : ℂ) (N : ℕ) :
    let Q := q ^ 2
    (∑ k ∈ Finset.range (2 * N + 1),
        watsonStandardEightPhiTerm
          (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
          ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
          ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) k) =
      (∑ n ∈ Finset.range (N + 1),
        centeredWatsonEightPhiTerm a q t N (n : ℤ)) +
      ∑ m ∈ Finset.range N,
        centeredWatsonEightPhiTerm a q t N (Int.negSucc m) := by
  dsimp only
  rw [← centeredRangeSum (centeredWatsonEightPhiTerm a q t N) N]
  apply Finset.sum_congr rfl
  intro k hk
  unfold centeredWatsonEightPhiTerm
  congr 2
  have hklt : k < 2 * N + 1 := Finset.mem_range.mp hk
  omega

/-- The fixed-radius Watson transformation in centered Cauchy orientation.
No limit, reciprocal-parameter endpoint, or correction-factor simplification
has been used: this is an exact equality of two finite centered sums. -/
theorem finiteWatsonCenteredIdentity (a q t : ℂ) (N : ℕ)
    (hreg : let Q := q ^ 2
      WatsonFiniteRegular
        (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
        ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
        ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N)) :
    let Q := q ^ 2
    ((∑ n ∈ Finset.range (N + 1),
        centeredWatsonEightPhiTerm a q t N (n : ℤ)) +
      ∑ m ∈ Finset.range N,
        centeredWatsonEightPhiTerm a q t N (Int.negSucc m)) =
      watsonStandardPrefactor
          (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
          ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) *
        ((∑ n ∈ Finset.range (N + 1),
          centeredWatsonFourPhiTerm a q t N (n : ℤ)) +
        ∑ m ∈ Finset.range N,
          centeredWatsonFourPhiTerm a q t N (Int.negSucc m)) := by
  dsimp only
  rw [← centeredWatsonEightPhiSum a q t N,
    ← centeredWatsonFourPhiSum a q t N]
  exact finiteWatsonSpecializedIdentity a q t N hreg

/-- The surviving very-well-poised summand on the right of Bailey's
transformation, again homogenized in `t=-τ/q`. -/
noncomputable def rightDeformationTerm (a q t : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n /
      (Upstream.finiteQPoch (-a) (q ^ 2) n *
        Upstream.finiteQPoch (a ^ 2 * q ^ 2 * t) (q ^ 2) n) *
    (-a ^ 3) ^ n * inverseParameterDeformation (q ^ 2) t n *
      (q ^ 2) ^ (n ^ 2)

/-- The simplified natural-index summand on the right of Bailey's (3.2.4)
before taking `τ → 0`. -/
noncomputable def baileyRightPositiveTerm (a q τ : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-q / τ) (q ^ 2) n /
    (Upstream.finiteQPoch (-a) (q ^ 2) n *
      Upstream.finiteQPoch (-a ^ 2 * q * τ) (q ^ 2) n) *
    (a ^ 3 * τ / q) ^ n * (q ^ 2) ^ (n ^ 2)

/-- The right-side homogenization is also an exact coordinate change away
from `τ=0`. -/
theorem baileyRightPositiveTerm_eq_rightDeformationTerm
    (a q τ : ℂ) (hq : q ≠ 0) (hτ : τ ≠ 0) (n : ℕ) :
    baileyRightPositiveTerm a q τ n =
      rightDeformationTerm a q (-τ / q) n := by
  have ht : -τ / q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hτ) hq
  have hparam : 1 / (-τ / q) = -q / τ := by field_simp [hq, hτ]
  have hhom := finitePoch_inv_mul_pow_eq_deformation
    (q ^ 2) (-τ / q) ht n
  rw [hparam] at hhom
  have hden : a ^ 2 * q ^ 2 * (-τ / q) = -a ^ 2 * q * τ := by
    field_simp [hq]
  unfold baileyRightPositiveTerm rightDeformationTerm
  rw [hden, ← hhom]
  field_simp [hq]
  ring_nf
  rw [show (-1 : ℂ) ^ (n * 2) = 1 by
    rw [mul_comm, pow_mul]
    norm_num]
  ring

/-- The endpoint of the right deformation is the natural-index part of
`(1+aq²ⁿ)/(1+a) · a³ⁿqⁿ⁽³ⁿ⁻¹⁾`.  It is kept in finite-product form here;
the next lemma performs the one-step telescope. -/
theorem rightDeformationTerm_zero (a q : ℂ) (n : ℕ) :
    rightDeformationTerm a q 0 n =
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n /
          Upstream.finiteQPoch (-a) (q ^ 2) n *
        (a ^ 3) ^ n * q ^ (n * (3 * n - 1)) := by
  rw [rightDeformationTerm, inverseParameterDeformation_at_zero]
  simp only [mul_zero]
  simp [Upstream.finiteQPoch]
  have hsign : (-a ^ 3) ^ n * (-1 : ℂ) ^ n = (a ^ 3) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [show
      RNotesQseries.qPoch (-(a * q ^ 2)) (q ^ 2) n /
            RNotesQseries.qPoch (-a) (q ^ 2) n *
          (-a ^ 3) ^ n * ((-1 : ℂ) ^ n * (q ^ 2) ^ Nat.choose n 2) *
          (q ^ 2) ^ (n ^ 2) =
        RNotesQseries.qPoch (-(a * q ^ 2)) (q ^ 2) n /
            RNotesQseries.qPoch (-a) (q ^ 2) n *
          (((-a ^ 3) ^ n * (-1 : ℂ) ^ n) *
            ((q ^ 2) ^ Nat.choose n 2 * (q ^ 2) ^ (n ^ 2))) by ring,
    hsign, ← pow_add]
  have hexp : 2 * (Nat.choose n 2 + n ^ 2) = n * (3 * n - 1) := by
    by_cases hn : n = 0
    · simp [hn]
    · have hchoose : 2 * Nat.choose n 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n)
      have hdecomp : 3 * n - 1 = (n - 1) + 2 * n := by omega
      calc
        2 * (Nat.choose n 2 + n ^ 2) =
            2 * Nat.choose n 2 + 2 * n ^ 2 := by ring
        _ = n * (n - 1) + 2 * n ^ 2 := by rw [hchoose]
        _ = n * ((n - 1) + 2 * n) := by ring
        _ = n * (3 * n - 1) := by rw [hdecomp]
  have hqexp :
      (q ^ 2) ^ (Nat.choose n 2 + n ^ 2) =
        q ^ (n * (3 * n - 1)) := by
    rw [← pow_mul, hexp]
  rw [hqexp]
  ring

/-- The finite quotient in the preceding endpoint telescopes to
`(1+aq²ⁿ)/(1+a)`. -/
theorem rightEndpoint_telescope (a q : ℂ) (ha : 1 + a ≠ 0)
    (hden : ∀ n : ℕ, Upstream.finiteQPoch (-a) (q ^ 2) n ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n /
        Upstream.finiteQPoch (-a) (q ^ 2) n =
      (1 + a * (q ^ 2) ^ n) / (1 + a) := by
  have hshift := finiteQPoch_parameter_shift (-a) (q ^ 2) n
  have hshift' :
      (1 + a) * Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n =
        (1 + a * (q ^ 2) ^ n) *
          Upstream.finiteQPoch (-a) (q ^ 2) n := by
    simpa [neg_mul, sub_neg_eq_add] using hshift
  have harg : -(a * q ^ 2) = -a * q ^ 2 := by ring
  rw [← harg]
  rw [← harg] at hshift'
  field_simp [ha, hden n]
  linear_combination hshift'

/-- The denominator-cleared negative-index telescope.  It is the shifted
finite-product identity at parameter `-1/a`, multiplied by `a`; unlike its
quotient corollary it remains valid when either finite product vanishes. -/
theorem rightEndpoint_telescope_neg_cleared (a q : ℂ) (ha : a ≠ 0)
    (m : ℕ) :
    (1 + a) * Upstream.finiteQPoch (-q ^ 2 / a) (q ^ 2) m =
      (a + (q ^ 2) ^ m) *
        Upstream.finiteQPoch (-1 / a) (q ^ 2) m := by
  have hshift := finiteQPoch_parameter_shift (-1 / a) (q ^ 2) m
  have hparam : (-1 / a) * q ^ 2 = -q ^ 2 / a := by
    field_simp [ha]
  rw [hparam] at hshift
  field_simp [ha] at hshift ⊢
  convert hshift using 1 <;> (try rfl) <;> ring

/-- On the ordinary quotient locus, the negative very-well-poised product
ratio telescopes to `(a+q²ᵐ)/(1+a)`.  The only cancellation hypotheses are
the two literal denominators of this quotient. -/
theorem rightEndpoint_telescope_neg (a q : ℂ) (ha₀ : a ≠ 0)
    (ha : 1 + a ≠ 0)
    (hden : ∀ m : ℕ, Upstream.finiteQPoch (-1 / a) (q ^ 2) m ≠ 0)
    (m : ℕ) :
    Upstream.finiteQPoch (-q ^ 2 / a) (q ^ 2) m /
        Upstream.finiteQPoch (-1 / a) (q ^ 2) m =
      (a + (q ^ 2) ^ m) / (1 + a) := by
  have hcleared := rightEndpoint_telescope_neg_cleared a q ha₀ m
  apply (div_eq_div_iff (hden m) ha).2
  simpa [mul_comm] using hcleared

/-- Combined endpoint formula for a natural bilateral index. -/
theorem rightDeformationTerm_zero_telescope (a q : ℂ)
    (ha : 1 + a ≠ 0)
    (hden : ∀ n : ℕ, Upstream.finiteQPoch (-a) (q ^ 2) n ≠ 0) (n : ℕ) :
    rightDeformationTerm a q 0 n =
      (1 + a * (q ^ 2) ^ n) / (1 + a) *
        (a ^ 3) ^ n * q ^ (n * (3 * n - 1)) := by
  rw [rightDeformationTerm_zero,
    rightEndpoint_telescope a q ha hden n]

/-- Combined endpoint formula for a strictly negative bilateral index,
still indexed by its positive magnitude `m`. -/
theorem rightNegativeDeformationTerm_zero_telescope (a q : ℂ)
    (ha₀ : a ≠ 0) (ha : 1 + a ≠ 0)
    (hden : ∀ m : ℕ, Upstream.finiteQPoch (-1 / a) (q ^ 2) m ≠ 0)
    (m : ℕ) :
    rightNegativeDeformationTerm a q 0 m =
      (a + (q ^ 2) ^ m) / (1 + a) *
        (a⁻¹ ^ 3) ^ m * q ^ (m * (3 * m - 1)) := by
  rw [rightNegativeDeformationTerm_zero,
    rightEndpoint_telescope_neg a q ha₀ ha hden m]

/-! ## The bilateral theta split after Bailey's transformation -/

/-- The paired summand obtained after the `τ → 0` specialization of
Bailey's transformation.  It deliberately retains Ramanujan theta terms:
the following lemmas identify both its sum and its explicit Laurent form. -/
noncomputable def baileyThetaTerm (a q : ℂ) (n : ℤ) : ℂ :=
  ramanujanThetaTerm (a ^ 3 * q ^ 2) (a⁻¹ ^ 3 * q ^ 4) n +
    a * ramanujanThetaTerm (a ^ 3 * q ^ 4) (a⁻¹ ^ 3 * q ^ 2) n

/-- At a nonnegative bilateral index, the paired theta summand is the
very-well-poised endpoint printed in the proof of (3.4.1).  The two theta
components contribute respectively the `1` and `a q^(2n)` parts of the
factor `1 + a q^(2n)`. -/
theorem baileyThetaTerm_natCast (a q : ℂ) (ha : a ≠ 0) (n : ℕ) :
    baileyThetaTerm a q (n : ℤ) =
      (1 + a * (q ^ 2) ^ n) * (a ^ 3) ^ n *
        q ^ (n * (3 * n - 1)) := by
  rw [baileyThetaTerm, ramanujanThetaTerm_natCast,
    ramanujanThetaTerm_natCast]
  have hbase₁ :
      (a ^ 3 * q ^ 2) * (a⁻¹ ^ 3 * q ^ 4) = q ^ 6 := by
    field_simp [ha]
  have hbase₂ :
      (a ^ 3 * q ^ 4) * (a⁻¹ ^ 3 * q ^ 2) = q ^ 6 := by
    field_simp [ha]
  rw [hbase₁, hbase₂]
  unfold thetaNatTerm
  by_cases hn : n = 0
  · simp [hn]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have htri : 2 * Nat.choose n 2 + n = n ^ 2 := by
    have hchoose : 2 * Nat.choose n 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n)
    have hprev : n - 1 + 1 = n := Nat.sub_add_cancel hn1
    calc
      2 * Nat.choose n 2 + n = n * (n - 1) + n := by rw [hchoose]
      _ = n * ((n - 1) + 1) := by ring
      _ = n * n := by rw [hprev]
      _ = n ^ 2 := by ring
  have hthree : 1 ≤ 3 * n := by omega
  have hsub : 3 * n - 1 + 1 = 3 * n := Nat.sub_add_cancel hthree
  have hprod : n * (3 * n - 1) + n = 3 * n ^ 2 := by
    calc
      n * (3 * n - 1) + n = n * ((3 * n - 1) + 1) := by ring
      _ = n * (3 * n) := by rw [hsub]
      _ = 3 * n ^ 2 := by ring
  have hchoose : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n)
  have hthreeDecomp : 3 * n - 1 = 3 * (n - 1) + 2 := by omega
  have hexp₁ :
      2 * n + 6 * Nat.choose n 2 = n * (3 * n - 1) := by
    calc
      2 * n + 6 * Nat.choose n 2 =
          2 * n + 3 * (2 * Nat.choose n 2) := by ring
      _ = 2 * n + 3 * (n * (n - 1)) := by rw [hchoose]
      _ = n * (3 * (n - 1) + 2) := by ring
      _ = n * (3 * n - 1) := by rw [hthreeDecomp]
  have hexp₂ :
      4 * n + 6 * Nat.choose n 2 = n * (3 * n - 1) + 2 * n := by
    rw [show 4 * n + 6 * Nat.choose n 2 =
      (2 * n + 6 * Nat.choose n 2) + 2 * n by ring, hexp₁]
  have hq₁ : (q ^ 2) ^ n * (q ^ 6) ^ Nat.choose n 2 =
      q ^ (n * (3 * n - 1)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, hexp₁]
  have hq₂ : (q ^ 4) ^ n * (q ^ 6) ^ Nat.choose n 2 =
      q ^ (n * (3 * n - 1) + 2 * n) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, hexp₂]
  rw [mul_pow, mul_pow,
    show (a ^ 3) ^ n * (q ^ 2) ^ n * (q ^ 6) ^ Nat.choose n 2 =
      (a ^ 3) ^ n * ((q ^ 2) ^ n * (q ^ 6) ^ Nat.choose n 2) by ring,
    hq₁,
    show (a ^ 3) ^ n * (q ^ 4) ^ n * (q ^ 6) ^ Nat.choose n 2 =
      (a ^ 3) ^ n * ((q ^ 4) ^ n * (q ^ 6) ^ Nat.choose n 2) by ring,
    hq₂, pow_add, ← pow_mul q 2 n]
  ring

/-- At a negative natural bilateral index, the paired theta summand is the
factor complementary to the positive very-well-poised telescope.  The first
theta component supplies `q²ᵐ` and the second supplies `a`; their common
weight is `(a⁻¹ ^ 3)^ᵐ q^ᵐ⁽³ᵐ⁻¹⁾`. -/
theorem baileyThetaTerm_neg_natCast (a q : ℂ) (ha : a ≠ 0) (m : ℕ) :
    baileyThetaTerm a q (-(m : ℤ)) =
      (a + (q ^ 2) ^ m) * (a⁻¹ ^ 3) ^ m *
        q ^ (m * (3 * m - 1)) := by
  rw [baileyThetaTerm, ramanujanThetaTerm_neg_natCast,
    ramanujanThetaTerm_neg_natCast]
  have hbase₁ :
      (a ^ 3 * q ^ 2) * (a⁻¹ ^ 3 * q ^ 4) = q ^ 6 := by
    field_simp [ha]
  have hbase₂ :
      (a ^ 3 * q ^ 4) * (a⁻¹ ^ 3 * q ^ 2) = q ^ 6 := by
    field_simp [ha]
  rw [hbase₁, hbase₂]
  unfold thetaNatTerm
  have hchoose : 2 * Nat.choose m 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one m)
  have hexp : 2 * m + 6 * Nat.choose m 2 = m * (3 * m - 1) := by
    by_cases hm : m = 0
    · simp [hm]
    · have hdecomp : 3 * m - 1 = 3 * (m - 1) + 2 := by omega
      calc
        2 * m + 6 * Nat.choose m 2 =
            2 * m + 3 * (2 * Nat.choose m 2) := by ring
        _ = 2 * m + 3 * (m * (m - 1)) := by rw [hchoose]
        _ = m * (3 * (m - 1) + 2) := by ring
        _ = m * (3 * m - 1) := by rw [hdecomp]
  have hq₂ :
      (q ^ 2) ^ m * (q ^ 6) ^ Nat.choose m 2 =
        q ^ (m * (3 * m - 1)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, hexp]
  have hq₄ :
      (q ^ 4) ^ m * (q ^ 6) ^ Nat.choose m 2 =
        q ^ (m * (3 * m - 1)) * (q ^ 2) ^ m := by
    calc
      (q ^ 4) ^ m * (q ^ 6) ^ Nat.choose m 2 =
          q ^ (4 * m + 6 * Nat.choose m 2) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
      _ = q ^ ((2 * m + 6 * Nat.choose m 2) + 2 * m) := by
        congr 1
        ring
      _ = q ^ (m * (3 * m - 1)) * q ^ (2 * m) := by
        rw [hexp, pow_add]
      _ = q ^ (m * (3 * m - 1)) * (q ^ 2) ^ m := by
        rw [← pow_mul]
  rw [mul_pow, mul_pow,
    show (a⁻¹ ^ 3) ^ m * (q ^ 4) ^ m *
          (q ^ 6) ^ Nat.choose m 2 =
        (a⁻¹ ^ 3) ^ m *
          ((q ^ 4) ^ m * (q ^ 6) ^ Nat.choose m 2) by ring,
    hq₄,
    show (a⁻¹ ^ 3) ^ m * (q ^ 2) ^ m *
          (q ^ 6) ^ Nat.choose m 2 =
        (a⁻¹ ^ 3) ^ m *
          ((q ^ 2) ^ m * (q ^ 6) ^ Nat.choose m 2) by ring,
    hq₂]
  ring

/-- The negative-index endpoint of the centered very-well-poised
deformation is the paired theta term divided by the same global factor
`1+a` as on the nonnegative side.  The `negSucc` index records `-(r+1)`
without introducing an artificial positive-index subtype. -/
theorem rightNegativeDeformationTerm_zero_eq_baileyThetaTerm_negSucc
    (a q : ℂ) (ha₀ : a ≠ 0) (ha : 1 + a ≠ 0)
    (hden : ∀ m : ℕ, Upstream.finiteQPoch (-1 / a) (q ^ 2) m ≠ 0)
    (r : ℕ) :
    rightNegativeDeformationTerm a q 0 (r + 1) =
      baileyThetaTerm a q (Int.negSucc r) / (1 + a) := by
  rw [rightNegativeDeformationTerm_zero_telescope a q ha₀ ha hden (r + 1)]
  have hindex : (Int.negSucc r : ℤ) = -((r + 1 : ℕ) : ℤ) := by
    omega
  rw [hindex, baileyThetaTerm_neg_natCast a q ha₀ (r + 1)]
  field_simp [ha]

/-- The telescoped positive-index endpoint of Bailey's deformation is the
paired theta summand divided by the global factor `1+a`.  This is the exact
termwise bridge between the limiting very-well-poised series and the theta
series; no summation or limiting argument remains in this step. -/
theorem rightDeformationTerm_zero_eq_baileyThetaTerm_natCast
    (a q : ℂ) (ha₀ : a ≠ 0) (ha : 1 + a ≠ 0)
    (hden : ∀ n : ℕ, Upstream.finiteQPoch (-a) (q ^ 2) n ≠ 0) (n : ℕ) :
    rightDeformationTerm a q 0 n =
      baileyThetaTerm a q (n : ℤ) / (1 + a) := by
  rw [rightDeformationTerm_zero_telescope a q ha hden n,
    baileyThetaTerm_natCast a q ha₀ n]
  field_simp [ha]

/-- The bilateral theta series before it is split into Ramanujan's two
`f`-functions. -/
noncomputable def baileyThetaSeries (a q : ℂ) : ℂ :=
  ∑' n : ℤ, baileyThetaTerm a q n

/-- Both theta components converge on the chapter disk when `a ≠ 0`; their
common base product is `q⁶`. -/
theorem thetaComponentsSummable {a q : ℂ} (h : sourceDomain a q) :
    ThetaSummable (a ^ 3 * q ^ 2) (a⁻¹ ^ 3 * q ^ 4) ∧
      ThetaSummable (a ^ 3 * q ^ 4) (a⁻¹ ^ 3 * q ^ 2) := by
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 h.2
  have hinv3 : a⁻¹ ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero h.2)
  constructor
  · apply thetaSummable_of_norm_mul_lt_one
    convert hq6 using 1 <;> (try rfl)
    · congr 1
      field_simp [h.2]
  · apply thetaSummable_of_norm_mul_lt_one
    convert hq6 using 1 <;> (try rfl)
    · congr 1
      field_simp [h.2]

/-- The paired bilateral series is exactly the sum of the two theta
functions printed by Ramanujan.  This is the last series manipulation in the
source proof and uses only absolute summability. -/
theorem baileyThetaSeries_eq_thetaCombination {a q : ℂ}
    (h : sourceDomain a q) :
    baileyThetaSeries a q = thetaCombination a q := by
  have hs := thetaComponentsSummable h
  unfold baileyThetaSeries baileyThetaTerm thetaCombination ramanujanTheta
  rw [hs.1.tsum_add (hs.2.mul_left a), tsum_mul_left]

/-! ## Product normalization after the Bailey limit -/

/-- The product prefactor obtained directly from (3.2.4), including the
`1/(1+a)` created by telescoping
`(-aq²;q²)_n/(-a;q²)_n`. -/
noncomputable def baileyPrefactor (a q : ℂ) : ℂ :=
  qPochhammerInfinity (q / a) (q ^ 2) *
      qPochhammerInfinity (q ^ 2 / a) (q ^ 2) *
      qPochhammerInfinity (-a * q) (q ^ 2) /
    (qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
      qPochhammerInfinity (q ^ 2 / a ^ 2) (q ^ 2) *
      qPochhammerInfinity q (q ^ 2)) /
    (1 + a)

/-- Nonvanishing of the factors canceled in the printed product
simplification.  These are route conditions for the ordinary-quotient proof,
not additional claims made by Ramanujan. -/
def BaileyProductAdmissible (a q : ℂ) : Prop :=
  qPochhammerInfinity (q / a) (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity (q ^ 2 / a) (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity (-a * q) (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity (q ^ 2 / a ^ 2) (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity q (q ^ 2) ≠ 0 ∧
  1 + a ≠ 0 ∧
  qPochhammerInfinity (-a) (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity (-q ^ 2 / a) (q ^ 2) ≠ 0

/-- Converts a cross-multiplied product identity into equality of two
quotients while keeping both denominator cancellations explicit. -/
private theorem div_eq_div_of_cross_nonzero
    (A B C D : ℂ) (hB : B ≠ 0) (hD : D ≠ 0)
    (hcross : A * D = C * B) :
    A / B = C / D := by
  apply (div_eq_iff hB).2
  apply mul_left_cancel₀ hD
  have hCD : C = (C / D) * D :=
    (div_eq_iff hD).1 rfl
  calc
    D * A = A * D := mul_comm _ _
    _ = C * B := hcross
    _ = ((C / D) * D) * B := congrArg (fun x : ℂ => x * B) hCD
    _ = D * ((C / D) * B) := by ac_rfl

/-- Bailey's product prefactor is the quotient involving `ψ` and the third
theta factor in (3.4.1).  The proof follows the source line by line: pair
parameters `x,-x`, split products into even and odd factors, remove the
initial factor `1+a`, then invoke the product formulas for `ψ` and `f`. -/
theorem baileyPrefactor_eq_sourcePrefactor {a q : ℂ}
    (h : sourceDomain a q) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    baileyPrefactor a q =
      Chapter01.Entry_1_6_6.psi q / sourceProductDenominator a q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  have hThetaBase : a * (q ^ 2 / a) = q ^ 2 := by
    have hcancel : (q ^ 2 / a) * a = q ^ 2 :=
      ((div_eq_iff h.2).1 rfl).symm
    calc
      a * (q ^ 2 / a) = (q ^ 2 / a) * a := mul_comm _ _
      _ = q ^ 2 := hcancel
  have hAQ2 : (a * q) ^ 2 = a ^ 2 * q ^ 2 := by ring
  have hQA2 : (q / a) ^ 2 = q ^ 2 / a ^ 2 := by rw [div_pow]
  have hNegAQparam : -(a * q) = -a * q := by ring
  have hNegQAparam : -(q / a) = -q / a := by ring
  have hAQodd : (a * q) * q = a * q ^ 2 := by ring
  have hNegAQodd : (-a * q) * q = -a * q ^ 2 := by ring
  have hQAodd : (q / a) * q = q ^ 2 / a := by ring
  have hNegQAodd : (-q / a) * q = -q ^ 2 / a := by ring
  have hThetaNeg : -(q ^ 2 / a) = -q ^ 2 / a := by ring
  have hsplitAQ := qPochhammerInfinity_even_odd (a * q) q h.1
  have hsplitNegAQ := qPochhammerInfinity_even_odd (-a * q) q h.1
  have hsplitQA := qPochhammerInfinity_even_odd (q / a) q h.1
  have hsplitNegQA := qPochhammerInfinity_even_odd (-q / a) q h.1
  have hpairAQ := qPochhammerInfinity_mul_neg (a * q) q h.1
  have hpairQA := qPochhammerInfinity_mul_neg (q / a) q h.1
  rw [hAQodd] at hsplitAQ
  rw [hNegAQodd] at hsplitNegAQ
  rw [hQAodd] at hsplitQA
  rw [hNegQAodd] at hsplitNegQA
  rw [hAQ2, hNegAQparam] at hpairAQ
  rw [hQA2, hNegQAparam] at hpairQA
  have hone := qPochhammerInfinity_one_step (-a) (q ^ 2) hq2
  have hstep :
      qPochhammerInfinity (-a) (q ^ 2) =
        (1 + a) * qPochhammerInfinity (-a * q ^ 2) (q ^ 2) := by
    simpa using hone
  have htheta := ramanujanTheta_eq_thetaProduct a (q ^ 2 / a)
    h.2 (div_ne_zero (pow_ne_zero 2 hq0) h.2) (by
      rw [hThetaBase]
      exact hq2)
  have hthetaExpanded :
      ramanujanTheta a (q ^ 2 / a) =
        qPochhammerInfinity (-a) (q ^ 2) *
        qPochhammerInfinity (-q ^ 2 / a) (q ^ 2) *
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    rw [htheta]
    unfold ramanujanThetaProduct
    rw [hThetaBase, hThetaNeg]
  have hn_q_a : qPochhammerInfinity (q / a) (q ^ 2) ≠ 0 := hbailey.1
  have hn_q2_a : qPochhammerInfinity (q ^ 2 / a) (q ^ 2) ≠ 0 := hbailey.2.1
  have hn_neg_aq : qPochhammerInfinity (-a * q) (q ^ 2) ≠ 0 := hbailey.2.2.1
  have hn_a2q2 : qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) ≠ 0 :=
    hbailey.2.2.2.1
  have hn_q2_a2 : qPochhammerInfinity (q ^ 2 / a ^ 2) (q ^ 2) ≠ 0 :=
    hbailey.2.2.2.2.1
  have hn_q_Q : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    hbailey.2.2.2.2.2.1
  have hn_one_add_a : 1 + a ≠ 0 := hbailey.2.2.2.2.2.2.1
  have hn_neg_a : qPochhammerInfinity (-a) (q ^ 2) ≠ 0 :=
    hbailey.2.2.2.2.2.2.2.1
  have hn_neg_q2_a : qPochhammerInfinity (-q ^ 2 / a) (q ^ 2) ≠ 0 :=
    hbailey.2.2.2.2.2.2.2.2
  have hn_aq_q : qPochhammerInfinity (a * q) q ≠ 0 := hden.2.2.1
  have hn_neg_q_a_Q : qPochhammerInfinity (-q / a) (q ^ 2) ≠ 0 :=
    hden.2.2.2.1
  have hq2Euler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  let X : ℂ :=
    qPochhammerInfinity (a * q) q *
      qPochhammerInfinity (-q / a) (q ^ 2) *
      qPochhammerInfinity (-a) (q ^ 2) *
      qPochhammerInfinity (-q ^ 2 / a) (q ^ 2)
  have hBaileyInner :
      qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
        qPochhammerInfinity (q ^ 2 / a ^ 2) (q ^ 2) *
        qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn_a2q2 hn_q2_a2) hn_q_Q
  have hBaileyDen :
      (qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
        qPochhammerInfinity (q ^ 2 / a ^ 2) (q ^ 2) *
        qPochhammerInfinity q (q ^ 2)) * (1 + a) ≠ 0 :=
    mul_ne_zero hBaileyInner hn_one_add_a
  have hX : X ≠ 0 := by
    dsimp [X]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero hn_aq_q hn_neg_q_a_Q) hn_neg_a)
      hn_neg_q2_a
  have hXq : X * qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    mul_ne_zero hX hn_q_Q
  have hXq2 : X * qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    mul_ne_zero hX hq2Euler
  have hBaileyReduced :
      baileyPrefactor a q =
        1 / (X * qPochhammerInfinity q (q ^ 2)) := by
    unfold baileyPrefactor
    rw [div_div]
    apply div_eq_div_of_cross_nonzero
    · exact hBaileyDen
    · exact hXq
    · dsimp [X]
      rw [← hsplitQA, ← hpairAQ, ← hpairQA,
        hsplitNegAQ, hsplitNegQA, hstep, one_mul]
      ac_rfl
  have hrecip := Chapter01.Entry_1_5_3.reciprocalProduct q h.1
  have hReciprocalReduced :
      1 / (X * qPochhammerInfinity q (q ^ 2)) =
        qPochhammerInfinity (-q) q / X := by
    apply div_eq_div_of_cross_nonzero
    · exact hXq
    · exact hX
    · calc
        1 * X = X := by simp
        _ = X * 1 := by simp
        _ = X * (qPochhammerInfinity (-q) q *
            qPochhammerInfinity q (q ^ 2)) := by rw [hrecip]
        _ = qPochhammerInfinity (-q) q *
            (X * qPochhammerInfinity q (q ^ 2)) := by ac_rfl
  have hSourceExpanded :
      sourceProductDenominator a q =
        X * qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    unfold sourceProductDenominator
    rw [hthetaExpanded]
    dsimp [X]
    ac_rfl
  have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct q h.1
  have hSourceReduced :
      Chapter01.Entry_1_6_6.psi q / sourceProductDenominator a q =
        qPochhammerInfinity (-q) q / X := by
    rw [hpsi, hSourceExpanded]
    apply div_eq_div_of_cross_nonzero
    · exact hXq2
    · exact hX
    · ac_rfl
  calc
    baileyPrefactor a q =
        1 / (X * qPochhammerInfinity q (q ^ 2)) := hBaileyReduced
    _ = qPochhammerInfinity (-q) q / X := hReciprocalReduced
    _ = Chapter01.Entry_1_6_6.psi q /
        sourceProductDenominator a q := hSourceReduced.symm

/-! ## Exact reduction to the new Bailey brick -/

/-- The source-faithful limiting specialization of Bailey's (3.2.4), after
the `τ` limit has been passed through both bilateral series but before either
side is rewritten into Ramanujan's printed notation. -/
noncomputable def baileyTransformStatement (a q : ℂ) : Prop :=
  baileyBilateralSeries a q =
    baileyPrefactor a q * baileyThetaSeries a q

/-- The single identity still supplied by the limiting specialization of
Bailey's (3.2.4).  All notation here has already been reduced to positive
finite q-Pochhammer indices, so a proof cannot hide negative-index or product
normalization work. -/
noncomputable def baileyLimitStatement (a q : ℂ) : Prop :=
  firstSeries a q + secondSeries a q =
    baileyPrefactor a q * baileyThetaSeries a q

/-- The bilateral Bailey transformation implies the source-series version
through the proved positive/negative decomposition. -/
theorem baileyLimitStatement_of_transform {a q : ℂ}
    (h : sourceDomain a q) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (htransform : baileyTransformStatement a q) :
    baileyLimitStatement a q := by
  rw [baileyTransformStatement,
    baileyBilateralSeries_eq_sourceSeries h hq0 hden] at htransform
  exact htransform

/-- Once the exact Bailey-limit brick is available, the source statement
follows only by the already proved theta split and product normalization.
This reduction theorem is intentionally unregistered: its hypothesis is the
remaining mathematical identity, not a permissible public capstone premise. -/
theorem statement_of_baileyLimit {a q : ℂ}
    (h : sourceDomain a q) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q)
    (hcore : baileyLimitStatement a q) :
    statement a q := by
  rw [baileyLimitStatement] at hcore
  rw [baileyThetaSeries_eq_thetaCombination h,
    baileyPrefactor_eq_sourcePrefactor h hq0 hden hbailey] at hcore
  unfold statement
  rw [hcore]
  ring

/-! ## The degenerate base -/

/-- At `q=0`, only the zeroth term of the first unilateral series survives. -/
@[simp] theorem firstSeries_zero (a : ℂ) : firstSeries a 0 = 1 := by
  rw [firstSeries, tsum_eq_single 0]
  · simp [firstTerm, Upstream.finiteQPoch]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hsq : 0 < n ^ 2 := pow_pos hnpos 2
    unfold firstTerm
    rw [zero_pow (Nat.ne_of_gt hsq)]
    ring

/-- At `q=0`, every term of the second series contains a strictly positive
power of `q`. -/
@[simp] theorem secondSeries_zero (a : ℂ) : secondSeries a 0 = 0 := by
  have hterm : (fun n : ℕ => secondTerm a 0 n) =
      (fun _ : ℕ => (0 : ℂ)) := by
    funext n
    unfold secondTerm
    rw [zero_pow (by omega : n + 1 ≠ 0)]
    ring
  rw [secondSeries, hterm, tsum_zero]

/-- The theta numerator at zero base is `1+a`. -/
@[simp] theorem thetaCombination_zero (a : ℂ) :
    thetaCombination a 0 = 1 + a := by
  simp [thetaCombination, ramanujanTheta_right_zero]

/-- The displayed product denominator at zero base is also `1+a`. -/
@[simp] theorem sourceProductDenominator_zero (a : ℂ) :
    sourceProductDenominator a 0 = 1 + a := by
  simp [sourceProductDenominator,
    Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base,
    ramanujanTheta_right_zero]

/-- Entry 3.4.1 is valid at the endpoint `q=0` whenever its displayed theta
denominator is nonzero.  This theorem will remove the temporary `q ≠ 0`
condition needed by the reciprocal-coordinate Bailey proof. -/
theorem statement_zero (a : ℂ) (_ha : a ≠ 0)
    (hden : DenominatorAdmissible a 0) : statement a 0 := by
  have hsum : 1 + a ≠ 0 := by
    have htheta := hden.2.2.2.2
    simpa [ramanujanTheta_right_zero] using htheta
  have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct 0 (by
    norm_num [Chapter01.Entry_1_6_6.chapterDomain])
  have hpsi0 : Chapter01.Entry_1_6_6.psi 0 = 1 := by
    simpa [Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base] using hpsi
  simp [statement, hpsi0, hsum]

end RNotes.PartII.Chapter03.Entry_3_4_1


