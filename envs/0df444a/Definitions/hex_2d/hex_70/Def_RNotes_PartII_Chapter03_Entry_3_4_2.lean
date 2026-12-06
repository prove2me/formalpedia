-- Prove2me | Definitions.hex_2d.hex_70.Def_RNotes_PartII_Chapter03_Entry_3_4_2
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:46:12.092535+00:00
-- url     : https://prove2.me/theorems/2d70192f-7fe6-5818-a9dd-54c9bff5b082
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2 of the rnote repository at 10f18208.

import Definitions.hex_c7.hex_2b.Def_RNotes_PartII_Chapter03_Entry_3_4_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.4.2

This entry is the companion of Entry 3.4.1 obtained from a different
specialization of Bailey's transformation (3.2.4).  The source first joins
the two displayed unilateral series into the bilateral series

`∑ n : ℤ, (-a*q;q²)_n / (a*q;q)_(2*n+1) * a^(n+1) * q^((n+1)²)`.

It then uses base `q²`, Bailey parameter `a²q²`, and
`(c,d,e,f)=(aq²,aq,-1/τ,-aq)`, before taking `τ → 0`.  This file starts with
the source-faithful analytic objects and the finite negative-index
reassembly.  The Bailey limit and final product normalization are kept as
later, separately auditable layers.

The printed phrase that `a` is arbitrary is again not literal: the display
contains `1/a`, `q²/a`, and `q⁶/a³`.  Moreover, ordinary quotient notation
requires every displayed finite and infinite denominator to be nonzero.
These two issues are recorded independently, rather than hidden by Lean's
totalized division.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes

/-! ## Source statement and regular locus -/

/-- The chapter convention in force at Entry 3.4.2 is `|q| < 1`; the source
adds no restriction to its phrase that `a` is an arbitrary complex number. -/
def printedDomain (_a q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The nonzero-parameter correction forced by the reciprocal parameters in
the printed formula.  Nonvanishing of the displayed product denominators is
kept in `DenominatorAdmissible`. -/
def sourceDomain (a q : ℂ) : Prop :=
  printedDomain a q ∧ a ≠ 0

/-- Regularity of every denominator family displayed in Entry 3.4.2.

The first two clauses cover the finite products in the two unilateral
series.  The remaining clauses cover the explicit scalar `a`, the two
infinite q-products, and the theta factor `f(q²/a,a)` on the right.  The
scalar clause is already implied by `sourceDomain`, but retaining it here
makes the displayed denominator auditable as a single object. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch (a * q) q (2 * n + 1) ≠ 0) ∧
  (∀ n : ℕ, Upstream.finiteQPoch (-q / a) (q ^ 2) (n + 1) ≠ 0) ∧
  a ≠ 0 ∧
  qPochhammerInfinity (a * q) q ≠ 0 ∧
  qPochhammerInfinity (-q / a) (q ^ 2) ≠ 0 ∧
  ramanujanTheta (q ^ 2 / a) a ≠ 0

/-- The source's printed domain permits `a=0`, although several parameters
in the displayed identity then involve division by `a`. -/
theorem printedDomain_allows_zero_parameter :
    ∃ a q : ℂ, printedDomain a q ∧ a = 0 := by
  exact ⟨0, 0, by norm_num [printedDomain], rfl⟩

/-- The first unilateral summand in (3.4.2).  Its natural-number index is the
source index `n ≥ 0` without a shift. -/
noncomputable def firstTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q) (q ^ 2) n /
      Upstream.finiteQPoch (a * q) q (2 * n + 1) *
    a ^ (n + 1) * q ^ ((n + 1) ^ 2)

/-- The first unilateral series in (3.4.2). -/
noncomputable def firstSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstTerm a q n

/-- The second printed summand, with source index `n=m+1`.  Writing its odd
product length as `2*m+1` avoids natural-number subtraction while remaining
definitionally equal to the printed length `2*(m+1)-1`. -/
noncomputable def secondTerm (a q : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch (1 / a) q (2 * m + 1) /
      Upstream.finiteQPoch (-q / a) (q ^ 2) (m + 1) *
    q ^ (m + 1)

/-- The second unilateral series in (3.4.2), corresponding to source indices
`n ≥ 1`. -/
noncomputable def secondSeries (a q : ℂ) : ℂ :=
  ∑' m : ℕ, secondTerm a q m

/-! ## Absolute convergence of the source series -/

/-- The shifted quadratic weight in the first series is the Entry 3.4.1
theta majorant evaluated at `n+1`. -/
theorem shiftedQuadraticWeight_eq_thetaNatTerm (a q : ℂ) (n : ℕ) :
    a ^ (n + 1) * q ^ ((n + 1) ^ 2) =
      thetaNatTerm (a * q) (q ^ 2) (n + 1) :=
  Entry_3_4_1.quadraticWeight_eq_thetaNatTerm a q (n + 1)

/-- The first unilateral series converges absolutely.  Uniform bounds for
the numerator and reciprocal denominator leave a shifted theta term, whose
quadratic q-decay is summable on the chapter disk. -/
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
      (a * q) q h.1 hden.2.2.2.1
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (-a * q) (q ^ 2) 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch (a * q) q 0)⁻¹).trans (hC₂ 0)
  have htheta : Summable
      (fun n : ℕ => ‖thetaNatTerm (a * q) (q ^ 2) (n + 1)‖) := by
    simpa [Function.comp_def] using
      (summable_thetaNatTerm (a * q) (q ^ 2) hq2).norm.comp_injective
        Nat.succ_injective
  have hmajor : Summable
      (fun n : ℕ => (C₁ * C₂) *
        ‖thetaNatTerm (a * q) (q ^ 2) (n + 1)‖) :=
    htheta.mul_left (C₁ * C₂)
  apply hmajor.of_norm_bounded
  intro n
  have hweight : ‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2) =
      ‖thetaNatTerm (a * q) (q ^ 2) (n + 1)‖ := by
    simpa only [norm_mul, norm_pow] using
      congrArg norm (shiftedQuadraticWeight_eq_thetaNatTerm a q n)
  rw [firstTerm, norm_mul, norm_mul, norm_pow, norm_pow,
    div_eq_mul_inv, norm_mul]
  have hcoeff :
      ‖Upstream.finiteQPoch (-a * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (a * q) q (2 * n + 1))⁻¹‖ ≤ C₁ * C₂ :=
    mul_le_mul (hC₁ n) (hC₂ (2 * n + 1)) (norm_nonneg _) hC₁0
  calc
    ‖Upstream.finiteQPoch (-a * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (a * q) q (2 * n + 1))⁻¹‖ *
          ‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2) =
        (‖Upstream.finiteQPoch (-a * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (a * q) q (2 * n + 1))⁻¹‖) *
          (‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2)) := by ring
    _ = (‖Upstream.finiteQPoch (-a * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (a * q) q (2 * n + 1))⁻¹‖) *
          ‖thetaNatTerm (a * q) (q ^ 2) (n + 1)‖ := by rw [hweight]
    _ ≤ (C₁ * C₂) * ‖thetaNatTerm (a * q) (q ^ 2) (n + 1)‖ :=
      mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- The second unilateral series converges absolutely after uniform finite
product bounds reduce it to the shifted geometric series `|q|^(m+1)`. -/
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
      (-q / a) (q ^ 2) hq2 hden.2.2.2.2.1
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
      ‖Upstream.finiteQPoch (1 / a) q (2 * n + 1)‖ *
          ‖(Upstream.finiteQPoch (-q / a) (q ^ 2) (n + 1))⁻¹‖ ≤
        C₁ * C₂ :=
    mul_le_mul (hC₁ (2 * n + 1)) (hC₂ (n + 1))
      (norm_nonneg _) hC₁0
  calc
    ‖Upstream.finiteQPoch (1 / a) q (2 * n + 1)‖ *
          ‖(Upstream.finiteQPoch (-q / a) (q ^ 2) (n + 1))⁻¹‖ *
          ‖q‖ ^ (n + 1) =
        ‖Upstream.finiteQPoch (1 / a) q (2 * n + 1)‖ *
          ‖(Upstream.finiteQPoch (-q / a) (q ^ 2) (n + 1))⁻¹‖ *
          (‖q‖ ^ n * ‖q‖) := by rw [pow_succ ‖q‖ n]
    _ ≤ (C₁ * C₂) * (‖q‖ ^ n * ‖q‖) :=
      mul_le_mul_of_nonneg_right hcoeff
        (mul_nonneg (pow_nonneg (norm_nonneg q) n) (norm_nonneg q))
    _ = C₁ * C₂ * ‖q‖ * ‖q‖ ^ n := by ring

/-! ## Literal right side -/

/-- The numerator displayed on the right of (3.4.2). -/
noncomputable def sourceNumerator (a q : ℂ) : ℂ :=
  q * Chapter01.Entry_1_6_6.psi q *
    ramanujanTheta (q ^ 6 / a ^ 3) (a ^ 3)

/-- The complete product denominator displayed on the right of (3.4.2). -/
noncomputable def sourceProductDenominator (a q : ℂ) : ℂ :=
  a * qPochhammerInfinity (a * q) q *
    qPochhammerInfinity (-q / a) (q ^ 2) *
    ramanujanTheta (q ^ 2 / a) a

/-- Entry 3.4.2 in the source's two-unilateral-series presentation. -/
noncomputable def statement (a q : ℂ) : Prop :=
  firstSeries a q - secondSeries a q =
    sourceNumerator a q / sourceProductDenominator a q

/-! ## Elimination of strict-negative bilateral indices -/

/-- The coefficient at bilateral index `-(m+1)`, expanded using the
negative-index convention (3.1.1).  The zero-based parameter `m` makes the
odd product length `2*m+1` and the quadratic exponent `m²` literal, avoiding
all natural-number subtraction in the subsequent finite algebra. -/
noncomputable def negativeBilateralTerm (a q : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch ((a * q) * q⁻¹ ^ (2 * m + 1)) q (2 * m + 1) /
      Upstream.finiteQPoch
        ((-a * q) * (q ^ 2)⁻¹ ^ (m + 1)) (q ^ 2) (m + 1) *
    (a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2)

/-- Factors two quotient blocks without assuming that the passive product
`Q` is nonzero.  This small totalized-division lemma lets the scalar
normalization proceed without exposing either finite q-Pochhammer product to
`field_simp`. -/
private theorem quotient_block_factor
    {K : Type*} [Field K]
    (A B P Q : K) (hB : B ≠ 0) :
    (A * P) / (B * Q) = (A / B) * (P / Q) := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · have hBQ : B * Q ≠ 0 := mul_ne_zero hB hQ
    have hAB : A / B * B = A := ((div_eq_iff hB).1 rfl).symm
    have hPQ : P / Q * Q = P := ((div_eq_iff hQ).1 rfl).symm
    apply (div_eq_iff hBQ).2
    calc
      A * P = (A / B * B) * (P / Q * Q) := by rw [hAB, hPQ]
      _ = (A / B * (P / Q)) * (B * Q) := by ac_rfl

/-- Scalar part of the odd finite-product reflection after its two remaining
q-Pochhammer blocks have been replaced by opaque atoms. -/
private noncomputable def oddScalarExpression
    (a q P Q : ℂ) (m : ℕ) : ℂ :=
  ((a * q) ^ (2 * m + 1) *
        q⁻¹ ^ ((2 * m + 1) * (m + 1)) * P) /
      ((a * q) ^ (m + 1) *
        q⁻¹ ^ ((m + 1) * (m + 2)) * Q) *
    (a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2)

/-- The monomial quotient in an odd reflection cancels to `q^(m+1)`.

The proof converts the symbolic natural powers produced by `field_simp` to
integer powers only long enough to normalize their exponents.  Keeping this
calculation separate is important: no cancellation hypothesis is ever
imposed on the finite products `P` and `Q`. -/
private theorem odd_scalar_core (a q : ℂ) (m : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) :
    ((a * q) ^ (2 * m + 1) *
          q⁻¹ ^ ((2 * m + 1) * (m + 1))) /
        ((a * q) ^ (m + 1) * q⁻¹ ^ ((m + 1) * (m + 2))) *
      (a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2) = q ^ (m + 1) := by
  have haexp :
      a * a ^ (1 + (m : ℤ) * 2) = a ^ (2 + (m : ℤ) * 2) := by
    calc
      a * a ^ (1 + (m : ℤ) * 2) =
          a ^ (1 : ℤ) * a ^ (1 + (m : ℤ) * 2) := by rw [zpow_one]
      _ = a ^ ((1 : ℤ) + (1 + (m : ℤ) * 2)) :=
        (zpow_add₀ ha _ _).symm
      _ = a ^ (2 + (m : ℤ) * 2) := by congr 1 <;> ring
  have hqexp :
      q ^ (1 + (m : ℤ) * 2) *
          q ^ (2 + (m : ℤ) * 3 + (m : ℤ) ^ 2) * q ^ ((m : ℤ) ^ 2) =
        q ^ (1 + (m : ℤ) * 3 + (m : ℤ) ^ 2 * 2) *
          q ^ (2 + (m : ℤ) * 2) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    ring
  have haSquare :
      (a ^ (1 + (m : ℤ))) ^ (2 : ℕ) = a ^ (2 + (m : ℤ) * 2) := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  have hqSquare :
      (q ^ (1 + (m : ℤ))) ^ (2 : ℕ) = q ^ (2 + (m : ℤ) * 2) := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  simp only [inv_pow]
  field_simp [ha, hq]
  group
  simp_rw [mul_zpow]
  push_cast
  have hRHS :
      q ^ (1 + (m : ℤ) * 3 + (m : ℤ) ^ 2 * 2) *
          (a ^ (1 + (m : ℤ)) * q ^ (1 + (m : ℤ))) *
          a ^ (1 + (m : ℤ)) * q ^ (1 + (m : ℤ)) =
        q ^ (1 + (m : ℤ) * 3 + (m : ℤ) ^ 2 * 2) *
          (a ^ (1 + (m : ℤ))) ^ (2 : ℕ) *
          (q ^ (1 + (m : ℤ))) ^ (2 : ℕ) := by ring
  rw [hRHS, haSquare, hqSquare]
  calc
    a * (a ^ (1 + (m : ℤ) * 2) * q ^ (1 + (m : ℤ) * 2)) *
          q ^ (2 + (m : ℤ) * 3 + (m : ℤ) ^ 2) * q ^ ((m : ℤ) ^ 2) =
        (a * a ^ (1 + (m : ℤ) * 2)) *
          (q ^ (1 + (m : ℤ) * 2) *
            q ^ (2 + (m : ℤ) * 3 + (m : ℤ) ^ 2) *
            q ^ ((m : ℤ) ^ 2)) := by ring
    _ = a ^ (2 + (m : ℤ) * 2) *
        (q ^ (1 + (m : ℤ) * 3 + (m : ℤ) ^ 2 * 2) *
          q ^ (2 + (m : ℤ) * 2)) := by rw [haexp, hqexp]
    _ = q ^ (1 + (m : ℤ) * 3 + (m : ℤ) ^ 2 * 2) *
        a ^ (2 + (m : ℤ) * 2) * q ^ (2 + (m : ℤ) * 2) := by ring

/-- After the product atoms are separated, `odd_scalar_core` performs all
remaining cancellation. -/
private theorem oddScalarExpression_eq (a q P Q : ℂ) (m : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) :
    oddScalarExpression a q P Q m = (P / Q) * q ^ (m + 1) := by
  unfold oddScalarExpression
  let A : ℂ := (a * q) ^ (2 * m + 1) *
    q⁻¹ ^ ((2 * m + 1) * (m + 1))
  let B : ℂ := (a * q) ^ (m + 1) *
    q⁻¹ ^ ((m + 1) * (m + 2))
  change (A * P) / (B * Q) * (a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2) =
    (P / Q) * q ^ (m + 1)
  have hB : B ≠ 0 := by
    dsimp [B]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero ha hq))
      (pow_ne_zero _ (inv_ne_zero hq))
  have hscalar :
      A / B * (a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2) = q ^ (m + 1) := by
    dsimp [A, B]
    exact odd_scalar_core a q m ha hq
  rw [quotient_block_factor A B P Q hB]
  calc
    (A / B * (P / Q)) * (a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2) =
        (P / Q) *
          (A / B * (a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2)) := by ac_rfl
    _ = (P / Q) * q ^ (m + 1) := by rw [hscalar]

/-- An odd power retains the minus sign introduced by reversing the numerator
finite q-Pochhammer product. -/
private theorem neg_pow_two_mul_add_one (x : ℂ) (m : ℕ) :
    (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) := by
  rw [pow_add, pow_one, pow_mul, pow_add, pow_one, pow_mul]
  ring

/-- The doubled sign in the reversed denominator restores `a*q`. -/
private theorem neg_neg_mul (a q : ℂ) : -(-a * q) = a * q := by
  ring

/-- Parameter normalization in the reversed odd numerator. -/
private theorem q_div_mul_self (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) :
    q / (a * q) = 1 / a := by
  field_simp [ha, hq]

/-- Parameter normalization in the reversed denominator. -/
private theorem q_sq_div_neg_mul (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) :
    q ^ 2 / (-a * q) = -q / a := by
  field_simp [ha, hq]

/-- The triangular exponent of the odd length `2*m+1`. -/
private theorem triangular_two_mul_add_one (m : ℕ) :
    (2 * m + 1) * (2 * m + 2) / 2 = (2 * m + 1) * (m + 1) := by
  rw [show 2 * m + 2 = 2 * (m + 1) by ring,
    show (2 * m + 1) * (2 * (m + 1)) =
      2 * ((2 * m + 1) * (m + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- Reexpresses the denominator's triangular inverse power at base `q²` as
a single inverse power at base `q`. -/
private theorem sq_inv_pow_triangular (q : ℂ) (N : ℕ) :
    (q ^ 2)⁻¹ ^ (N * (N + 1) / 2) = q⁻¹ ^ (N * (N + 1)) := by
  have htriDouble : 2 * (N * (N + 1) / 2) = N * (N + 1) :=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one N)
  calc
    (q ^ 2)⁻¹ ^ (N * (N + 1) / 2) =
        (q⁻¹ ^ 2) ^ (N * (N + 1) / 2) := by simp only [inv_pow]
    _ = q⁻¹ ^ (2 * (N * (N + 1) / 2)) := by rw [pow_mul]
    _ = q⁻¹ ^ (N * (N + 1)) := by rw [htriDouble]

/-- Literal output of applying finite-product reversal to both product
blocks, before the odd sign, parameters, and scalar powers are normalized. -/
private noncomputable def negativeBilateralReversedRaw
    (a q : ℂ) (m : ℕ) : ℂ :=
  ((-(a * q)) ^ (2 * m + 1) *
        q⁻¹ ^ ((2 * m + 1) * (2 * m + 2) / 2) *
        Upstream.finiteQPoch (q / (a * q)) q (2 * m + 1)) /
      ((-(-a * q)) ^ (m + 1) *
        (q ^ 2)⁻¹ ^ ((m + 1) * (m + 2) / 2) *
        Upstream.finiteQPoch (q ^ 2 / (-a * q)) (q ^ 2) (m + 1)) *
    (a * a⁻¹ ^ (m + 1)) * q ^ (m ^ 2)

/-- Product reversal alone converts the source's strict-negative bilateral
coefficient into the raw expression. -/
private theorem negativeBilateralTerm_eq_raw (a q : ℂ)
    (ha : a ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    negativeBilateralTerm a q m = negativeBilateralReversedRaw a q m := by
  have haq : a * q ≠ 0 := mul_ne_zero ha hq
  have hneg : -a * q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) hq
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  unfold negativeBilateralTerm negativeBilateralReversedRaw
  rw [Entry_3_4_1.finiteQPoch_reverse
      (a * q) q haq hq (2 * m + 1)]
  rw [Entry_3_4_1.finiteQPoch_reverse
      (-a * q) (q ^ 2) hneg hq2 (m + 1)]

/-- Normalizing the raw reversed expression leaves the negative of the
second source summand.  The negative sign is exactly the parity of the odd
numerator length; it is not inserted by the bilateral-series definition. -/
theorem negativeBilateralTerm_eq_neg_secondTerm (a q : ℂ)
    (ha : a ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    negativeBilateralTerm a q m = -secondTerm a q m := by
  let P := Upstream.finiteQPoch (1 / a) q (2 * m + 1)
  let Q := Upstream.finiteQPoch (-q / a) (q ^ 2) (m + 1)
  have hnormalize :
      negativeBilateralReversedRaw a q m =
        -(oddScalarExpression a q P Q m) := by
    unfold negativeBilateralReversedRaw oddScalarExpression
    dsimp only [P, Q]
    rw [neg_pow_two_mul_add_one (a * q) m,
      neg_neg_mul a q,
      q_div_mul_self a q ha hq,
      q_sq_div_neg_mul a q ha hq,
      triangular_two_mul_add_one m,
      sq_inv_pow_triangular q (m + 1)]
    ring
  calc
    negativeBilateralTerm a q m = negativeBilateralReversedRaw a q m :=
      negativeBilateralTerm_eq_raw a q ha hq m
    _ = -(oddScalarExpression a q P Q m) := hnormalize
    _ = -((P / Q) * q ^ (m + 1)) := by
      rw [oddScalarExpression_eq a q P Q m ha hq]
    _ = -secondTerm a q m := by rfl

/-! ## Reassembly as the bilateral series used by Bailey -/

/-- The bilateral coefficient of (3.4.3), with strict-negative indices
expanded through `negativeBilateralTerm`. -/
noncomputable def baileyBilateralTerm (a q : ℂ) : ℤ → ℂ :=
  Int.rec (firstTerm a q) (negativeBilateralTerm a q)

/-- The bilateral series in equation (3.4.3). -/
noncomputable def baileyBilateralSeries (a q : ℂ) : ℂ :=
  ∑' n : ℤ, baileyBilateralTerm a q n

/-- Absolute convergence of both printed unilateral series gives absolute
convergence of their reassembled bilateral series. -/
theorem baileyBilateralTerm_summable {a q : ℂ}
    (h : sourceDomain a q) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    Summable (baileyBilateralTerm a q) := by
  apply (firstTerm_summable h hden).int_rec
  exact (secondTerm_summable h hden).neg.congr fun m =>
    (negativeBilateralTerm_eq_neg_secondTerm a q h.2 hq0 m).symm

/-- Equations (3.1.1) and (3.4.3): the nonnegative and strict-negative
halves of the bilateral series are exactly the first source series and the
negative of the second source series. -/
theorem baileyBilateralSeries_eq_sourceSeries {a q : ℂ}
    (h : sourceDomain a q) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    baileyBilateralSeries a q = firstSeries a q - secondSeries a q := by
  have hfirst := firstTerm_summable h hden
  have hsecond := secondTerm_summable h hden
  have hnegative : Summable (negativeBilateralTerm a q) :=
    hsecond.neg.congr fun m =>
      (negativeBilateralTerm_eq_neg_secondTerm a q h.2 hq0 m).symm
  unfold baileyBilateralSeries baileyBilateralTerm firstSeries secondSeries
  rw [tsum_int_rec hfirst hnegative]
  rw [tsum_congr fun m =>
    negativeBilateralTerm_eq_neg_secondTerm a q h.2 hq0 m]
  rw [tsum_neg]
  ring

end RNotes.PartII.Chapter03.Entry_3_4_2


