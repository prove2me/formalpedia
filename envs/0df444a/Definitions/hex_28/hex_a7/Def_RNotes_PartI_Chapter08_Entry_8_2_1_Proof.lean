-- Prove2me | Definitions.hex_28.hex_a7.Def_RNotes_PartI_Chapter08_Entry_8_2_1_Proof
-- name    : RNotes_PartI_Chapter08_Entry_8_2_1_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:23:14.909721+00:00
-- url     : https://prove2.me/theorems/28a7c90a-1743-5799-a8ec-ea3693755b9f
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_1_Proof
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_1_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 152 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_1_Proof of the rnote repository at 10f18208.

import Definitions.hex_7c.hex_d4.Def_RNotes_PartI_Chapter08_Entry_8_2_1
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_55.hex_5c.Def_RNotes_Foundation_FiniteWatson
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_6f.hex_d5.Def_RNotes_PartII_Chapter03_Entry_3_4_2_HomogeneousEndpoint
import Definitions.hex_8e.hex_99.Def_RNotes_PartII_Chapter03_Entry_3_4_2_HomogeneousWatson
import Definitions.hex_49.hex_29.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EventualRegularity
import Definitions.hex_41.hex_4f.Def_RNotes_PartII_Chapter04_Entry_4_2_3_Finite
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential

set_option autoImplicit true
set_option relaxedAutoImplicit true
open ComplexConjugate

set_option maxHeartbeats 0

/-!
# Part I, Entry 8.2.1 Proof

Ramanujan's cubic theta function identity from Andrews-Berndt Part I,
printed page 203, equation (8.2.10).

The identity:
  ∑' n : ℕ, (-ω)^n q^{n(n+1)/2} (ωq;q)_n / (q^3;q^3)_n
    = (ωq;q)_∞ (q^2;q^3)_∞

where ω = exp(2πi/3) is the primitive cube root of unity.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_1_Proof

open RNotes.PartI.Chapter08.Entry_8_2_1
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open scoped BigOperators
open Filter Topology

/-! ## Bridge lemmas: local qPoch ↔ RNotes.Upstream.finiteQPoch -/

/-- The local qPoch matches RNotes.Upstream.finiteQPoch -/
theorem qPoch_eq_finiteQPoch (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n := by
  induction n with
  | zero =>
    simp [qPoch, RNotes.Upstream.finiteQPoch]
  | succ n ih =>
    simp_all [qPoch, RNotes.Upstream.finiteQPoch, Finset.prod_range_succ]

/-- The local qPochInf matches RNotes.qPochhammerInfinity -/
theorem qPochInf_eq_qPochhammerInfinity (a q : ℂ) :
    qPochInf a q = RNotes.qPochhammerInfinity a q := by
  rfl

/-- ω³ = 1 -/
theorem omega_cubed : omega ^ 3 = 1 := by
  rw [omega]
  rw [← Complex.exp_nat_mul]
  rw [show (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
    ring_nf]
  rw [Complex.exp_eq_one_iff]
  use 1
  norm_num

/-- cos(2π/3) = -1/2 -/
theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
  rw [Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
  norm_num

/-- sin(2π/3) = √3/2 -/
theorem sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
  rw [Real.sin_sub, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three]
  norm_num

/-- ω² + ω + 1 = 0 -/
theorem omega_squared_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  rw [omega, pow_two]
  simp [Complex.ext_iff, Complex.exp_re, Complex.exp_im]
  constructor
  · -- Real part: cos²(2π/3) - sin²(2π/3) + cos(2π/3) + 1 = 0
    rw [cos_two_pi_div_three, sin_two_pi_div_three]
    have : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [this]
  · -- Imaginary part: 2*cos(2π/3)*sin(2π/3) + sin(2π/3) = 0
    rw [cos_two_pi_div_three, sin_two_pi_div_three]
    have : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [this]

/-- ω² = -ω - 1 -/
theorem omega_squared_eq : omega ^ 2 = -omega - 1 := by
  have h : omega ^ 2 + omega + 1 = 0 := omega_squared_add_omega_add_one
  have : omega ^ 2 = -(omega + 1) := by
    rw [← add_eq_zero_iff_eq_neg]
    rw [show omega ^ 2 + (omega + 1) = omega ^ 2 + omega + 1 by ring]
    exact h
  rw [this]
  ring_nf

/-! ## Finite cubic product factorization

The key algebraic identity for Entry 8.2.1:
  (1 - x)(1 - ωx)(1 - ω²x) = 1 - x³

This lifts to finite q-Pochhammer products:
  (q³;q³)_n = (q;q)_n * (ωq;q)_n * (ω²q;q)_n
-/

/-- The termwise cubic factorization: (1 - x)(1 - ωx)(1 - ω²x) = 1 - x³ -/
theorem cubic_factorization_termwise (x : ℂ) :
    (1 - x) * (1 - omega * x) * (1 - omega ^ 2 * x) = 1 - x ^ 3 := by
  have hw : omega ^ 2 + omega + 1 = 0 := omega_squared_add_omega_add_one
  have hw3 : omega ^ 3 = 1 := omega_cubed
  linear_combination (-x + x ^ 2) * hw + (x ^ 2 - x ^ 3) * hw3


/-- The termwise cubic factorization in the form needed for q-Pochhammer:
    (1 - x)(1 - ωx)(1 - ω²x) = 1 - x³, with explicit left-association -/
theorem cubic_factorization_termwise_left (x : ℂ) :
    (1 - x) * (1 - omega * x) * (1 - omega ^ 2 * x) =
      ((1 - x) * (1 - omega * x)) * (1 - omega ^ 2 * x) := by
  ring_nf

/-- The cubic factorization applied to q * q^k with proper associativity -/
theorem cubic_factorization_qpow (q : ℂ) (k : ℕ) :
    1 - (q * q ^ k) ^ 3 =
      (1 - q * q ^ k) * (1 - omega * q * q ^ k) * (1 - omega ^ 2 * q * q ^ k) := by
  have h := cubic_factorization_termwise (q * q ^ k)
  have hasassoc : (1 - q * q ^ k) * (1 - omega * (q * q ^ k)) * (1 - omega ^ 2 * (q * q ^ k)) =
        (1 - q * q ^ k) * (1 - omega * q * q ^ k) * (1 - omega ^ 2 * q * q ^ k) := by
    ring_nf
  calc
    1 - (q * q ^ k) ^ 3 = (1 - q * q ^ k) * (1 - omega * (q * q ^ k)) * (1 - omega ^ 2 * (q * q ^ k)) := by
      rw [h]
    _ = (1 - q * q ^ k) * (1 - omega * q * q ^ k) * (1 - omega ^ 2 * q * q ^ k) := by
      rw [hasassoc]


/-- The finite cubic q-Pochhammer factorization:
    (q³;q³)_n = (q;q)_n * (ωq;q)_n * (ω²q;q)_n -/
theorem finite_cubic_qPoch_factorization (q : ℂ) (n : ℕ) :
    qPoch (q ^ 3) (q ^ 3) n = qPoch q q n * qPoch (omega * q) q n * qPoch (omega ^ 2 * q) q n := by
  rw [qPoch, qPoch, qPoch, qPoch]
  calc
    (∏ k ∈ Finset.range n, (1 - q ^ 3 * (q ^ 3) ^ k)) =
        ∏ k ∈ Finset.range n, (1 - q ^ 3 * q ^ (3 * k)) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [← pow_mul]
    _ = ∏ k ∈ Finset.range n, (1 - (q * q ^ k) ^ 3) := by
      apply Finset.prod_congr rfl
      intro k _
      have h : (q * q ^ k) ^ 3 = q ^ 3 * q ^ (3 * k) := by
        calc
          (q * q ^ k) ^ 3 = q ^ 3 * (q ^ k) ^ 3 := by rw [mul_pow]
          _ = q ^ 3 * q ^ (k * 3) := by
            rw [← pow_mul]
          _ = q ^ 3 * q ^ (3 * k) := by rw [Nat.mul_comm]
      rw [← h]
    _ = ∏ k ∈ Finset.range n,
          ((1 - q * q ^ k) * (1 - omega * q * q ^ k) * (1 - omega ^ 2 * q * q ^ k)) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [cubic_factorization_qpow q k]
    _ = (∏ k ∈ Finset.range n, (1 - q * q ^ k)) *
        (∏ k ∈ Finset.range n, (1 - omega * q * q ^ k)) *
        (∏ k ∈ Finset.range n, (1 - omega ^ 2 * q * q ^ k)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = qPoch q q n * qPoch (omega * q) q n * qPoch (omega ^ 2 * q) q n := by
      simp [qPoch]

/-! ## The series term -/

noncomputable def term (q : ℂ) (n : ℕ) : ℂ :=
  (-omega) ^ n * q ^ (n * (n + 1) / 2) * qPoch (omega * q) q n / qPoch (q ^ 3) (q ^ 3) n

/-! ## Denominator properties -/

/-- The denominator (q³;q³)_n is nonzero by the Regular hypothesis. -/
theorem denominator_ne_zero
    (q : ℂ) (hreg : Regular q) (n : ℕ) :
    qPoch (q ^ 3) (q ^ 3) n ≠ 0 :=
  hreg n

/-! ## Summability of the series -/

/-- The norm of omega is 1. -/
theorem omega_norm_one : ‖omega‖ = 1 := by
  have hnormcube : ‖omega‖ ^ 3 = (1 : ℝ) := by
    rw [← norm_pow, omega_cubed, norm_one]
  have hfactor :
      (‖omega‖ - 1) * (‖omega‖ ^ 2 + ‖omega‖ + 1) = 0 := by
    calc
      (‖omega‖ - 1) * (‖omega‖ ^ 2 + ‖omega‖ + 1) =
          ‖omega‖ ^ 3 - 1 := by ring
      _ = 0 := by rw [hnormcube]; ring
  have hpositive : ‖omega‖ ^ 2 + ‖omega‖ + 1 ≠ 0 := by
    intro h
    have : 0 < ‖omega‖ ^ 2 + ‖omega‖ + 1 := by
      nlinarith [sq_nonneg (‖omega‖), norm_nonneg omega]
    linarith
  have hzero : ‖omega‖ - 1 = 0 := by
    have : ‖omega‖ - 1 = 0 ∨ ‖omega‖ ^ 2 + ‖omega‖ + 1 = 0 := by
      apply mul_eq_zero.mp hfactor
    cases this <;> simp_all
  linarith

/-- Bound on the q-Pochhammer symbol |qPoch(a,q,n)| for |q| < 1. -/
theorem qPoch_norm_bound (a q : ℂ) (n : ℕ) :
    ‖qPoch a q n‖ ≤ ∏ k ∈ Finset.range n, (1 + ‖a‖ * ‖q‖ ^ k) := by
  rw [qPoch]
  simp only [norm_prod]
  apply Finset.prod_le_prod
  · intro i _
    positivity
  · intro i _
    calc
      ‖1 - a * q ^ i‖ ≤ ‖1‖ + ‖a * q ^ i‖ := norm_sub_le _ _
      _ = 1 + ‖a * q ^ i‖ := by simp
      _ = 1 + ‖a‖ * ‖q ^ i‖ := by rw [norm_mul]
      _ = 1 + ‖a‖ * ‖q‖ ^ i := by rw [norm_pow]

/-- The infinite product bound for qPoch_norm_bound. -/
theorem qPoch_norm_bound_infinite (a q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖qPoch a q n‖ ≤ C := by
  -- Use a simpler bound: each factor is bounded by (1 + |a|)
  -- so the product is bounded by (1 + |a|)^n
  -- But we need a uniform bound, so we use the fact that
  -- the infinite product converges
  have hgeom : Summable (fun k : ℕ => ‖a‖ * ‖q‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
  -- The infinite product ∏ (1 + |a|*|q|^k) converges
  have hprod_conv : Summable (fun k : ℕ => ‖a‖ * ‖q‖ ^ k) := hgeom
  -- Use the fact that exp(sum) bounds the product
  use Real.exp (∑' k : ℕ, ‖a‖ * ‖q‖ ^ k)
  intro n
  have hbound := qPoch_norm_bound a q n
  have hprod_bound : ∏ k ∈ Finset.range n, (1 + ‖a‖ * ‖q‖ ^ k) ≤
      Real.exp (∑' k : ℕ, ‖a‖ * ‖q‖ ^ k) := by
    -- Use the inequality 1 + x ≤ exp(x) for x ≥ 0
    have hfactor : ∀ k, 1 + ‖a‖ * ‖q‖ ^ k ≤ Real.exp (‖a‖ * ‖q‖ ^ k) := by
      intro k
      have hpos : 0 ≤ ‖a‖ * ‖q‖ ^ k := by positivity
      have := Real.add_one_le_exp (‖a‖ * ‖q‖ ^ k)
      linarith [add_comm 1 (‖a‖ * ‖q‖ ^ k)]
    calc
      ∏ k ∈ Finset.range n, (1 + ‖a‖ * ‖q‖ ^ k) ≤
          ∏ k ∈ Finset.range n, Real.exp (‖a‖ * ‖q‖ ^ k) := by
        apply Finset.prod_le_prod
        · intro k _
          positivity
        · intro k _
          exact hfactor k
      _ = Real.exp (∑ k ∈ Finset.range n, ‖a‖ * ‖q‖ ^ k) := by
        rw [← Real.exp_sum]
      _ ≤ Real.exp (∑' k : ℕ, ‖a‖ * ‖q‖ ^ k) := by
        apply Real.exp_le_exp.mpr
        have hsum : ∑ k ∈ Finset.range n, ‖a‖ * ‖q‖ ^ k ≤ ∑' k : ℕ, ‖a‖ * ‖q‖ ^ k := by
          refine Summable.sum_le_tsum (Finset.range n) ?_ ?_
          · intro i hi
            positivity
          · exact hgeom
        exact hsum
  calc
    ‖qPoch a q n‖ ≤ ∏ k ∈ Finset.range n, (1 + ‖a‖ * ‖q‖ ^ k) := hbound
    _ ≤ Real.exp (∑' k : ℕ, ‖a‖ * ‖q‖ ^ k) := hprod_bound

/-- The triangular exponent n*(n+1)/2 is at least n for n ≥ 1. -/
lemma triangular_exponent_bound (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  cases n with
  | zero => simp
  | succ n =>
    simp [Nat.mul_add, Nat.add_mul]
    ring_nf
    omega

/-- The series |q|^(n*(n+1)/2) is summable for |q| < 1. -/
theorem triangular_power_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖q‖ ^ (n * (n + 1) / 2)) := by
  -- Compare with geometric series |q|^n
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  refine hgeom.of_norm_bounded ?_
  intro n
  have hbound : n ≤ n * (n + 1) / 2 := triangular_exponent_bound n
  have hqpow : ‖q‖ ^ (n * (n + 1) / 2) ≤ ‖q‖ ^ n := by
    apply pow_le_pow_of_le_one (norm_nonneg q) (by linarith) hbound
  -- The norm of a nonnegative real is the real itself
  have hnonneg : 0 ≤ ‖q‖ ^ (n * (n + 1) / 2) := pow_nonneg (norm_nonneg q) _
  simp
  exact hqpow

/-! ## Watson bridge for Entry 8.2.1

The key insight from Q8100 is that Entry 8.2.1 can be proved by:
1. Using the finite cubic q-Pochhammer factorization
2. Applying Watson's 8φ7 → 4φ3 transformation with ω specialization
3. Taking limits using dominated convergence
4. Applying eulerProductSeries_eq_product at Q=q³, z=q²

The printed formula (8.2.12) in the source is obtained by taking limits in
Watson's formula with specific parameters. For Entry 8.2.1, the specialization
is a=ω, b=ω², and certain parameters going to infinity.
-/

/-- The Entry 8.2.1 LHS can be rewritten using the cubic factorization.

This is the first step toward connecting to Watson's transformation.
-/
noncomputable def entry821_lhs_term (q : ℂ) (n : ℕ) : ℂ :=
  (-omega) ^ n * q ^ (n * (n + 1) / 2) * qPoch (omega * q) q n / qPoch (q ^ 3) (q ^ 3) n

/-- The Entry 8.2.1 LHS series. -/
noncomputable def entry821_lhs (q : ℂ) : ℂ :=
  ∑' n : ℕ, entry821_lhs_term q n

/-! ## The Watson bridge (Q8115 implementation)

The following implements the Watson bridge following the exact parameter
specialization from Q8115:

1. Use finiteWatsonStandardIdentity_of_regular with parameters
   (omega*t, q, omega^2*t, 1/t, t, 1/t, N)
2. Take t → 0 at fixed N to get the finite endpoint identity
3. Take N → ∞ using dominated convergence

The key insight is that the terminating factor K(N,k) = (q^(-N);q)_k * q^(N*k)
simplifies to (-1)^k * q^(k*(k-1)/2) * (q;q)_N / (q;q)_(N-k), and the
cutoff coefficient R(N,k) = (q;q)_N / (q;q)_(N-k) tends to 1 as N → ∞.
-/

/-! ### Step 1: Handle q = 0 separately -/

/-- At q = 0, the entry821_lhs_term equals 1 at n=0 and 0 otherwise. -/
lemma entry821_lhs_term_zero (n : ℕ) :
    entry821_lhs_term (0 : ℂ) n = if n = 0 then 1 else 0 := by
  unfold entry821_lhs_term
  by_cases hn : n = 0
  · -- n = 0
    rw [hn]
    simp [pow_zero, qPoch, div_self]
  · -- n > 0
    have hexp : n * (n + 1) / 2 > 0 := by
      cases n with
      | zero => contradiction
      | succ n =>
        simp
        ring_nf
        omega
    have h : (0 : ℂ) ^ (n * (n + 1) / 2) = 0 := by
      -- For k > 0, 0^k = 0
      have : (n * (n + 1) / 2 : ℕ) > 0 := hexp
      have : (n * (n + 1) / 2 : ℕ) ≠ 0 := by
        intro hcontra
        linarith
      simp [this, zpow_ofNat]
      <;> simp_all [pow_pos]
    simp [hn, h, qPoch]

/-- At q = 0, entry821_lhs equals 1. -/
lemma entry821_lhs_zero : entry821_lhs (0 : ℂ) = 1 := by
  unfold entry821_lhs
  have h : (∑' n : ℕ, entry821_lhs_term (0 : ℂ) n) = ∑' n : ℕ, (if n = 0 then (1 : ℂ) else 0) := by
    apply tsum_congr
    intro n
    rw [entry821_lhs_term_zero n]
  rw [h]
  simp

/-- At q = 0, qPochInf (omega * 0) 0 equals 1. -/
lemma qPochInf_zero : qPochInf (omega * 0) (0 : ℂ) = 1 := by
  simp [qPochInf]

/-- At Q = 0, z = 0, eulerProductSeries equals 1. -/
lemma eulerProductSeries_zero :
    RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (0 : ℂ) (0 : ℂ) = 1 := by
  unfold RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries
  have hterm : ∀ n : ℕ, RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm (0 : ℂ) (0 : ℂ) n =
      if n = 0 then 1 else 0 := by
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm
    split_ifs with hn
    · -- n = 0
      simp [hn, RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular]
    · -- n > 0
      have : (0 : ℂ) ^ n = 0 := by
        cases n with
        | zero => contradiction
        | succ n => simp [pow_succ, pow_zero]
      simp [hn, this]
  have h : (∑' n : ℕ, RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm (0 : ℂ) (0 : ℂ) n) =
      ∑' n : ℕ, (if n = 0 then (1 : ℂ) else 0) := by
    apply tsum_congr
    intro n
    rw [hterm n]
  rw [h]
  simp

/-- At q = 0, both sides of the Watson bridge equal 1. -/
theorem entry821_lhs_eq_omega_qPochInf_times_eulerProductSeries_zero :
    entry821_lhs (0 : ℂ) = qPochInf (omega * 0) 0 * RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (0 ^ 3) (0 ^ 2) := by
  rw [entry821_lhs_zero]
  rw [qPochInf_zero]
  norm_num [pow_succ]
  rw [eulerProductSeries_zero]

/-! ### Step 2: The finite Watson endpoint at t = 0 -/

/-- The terminating factor K(N,k) = (q^(-N);q)_k * q^(N*k).

This simplifies using the identity
(q^(-N);q)_k * q^(N*k) = (-1)^k * q^(k*(k-1)/2) * (q;q)_N / (q;q)_(N-k)
for k ≤ N.
-/
noncomputable def entry821_terminatingCoeff (q : ℂ) (N k : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (q ^ (-N : ℤ)) q k * q ^ (N * k)

/-- The cutoff coefficient R(N,k) = (q;q)_N / (q;q)_(N-k) for k ≤ N.

This tends to 1 as N → ∞ for fixed k.
-/
noncomputable def entry821_cutoffCoeff (q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then
    RNotes.Upstream.finiteQPoch q q N / RNotes.Upstream.finiteQPoch q q (N - k)
  else 0

/-! ### Step 3: The 4φ3 and 8φ7 endpoint terms at t = 0 -/

/-- The 4φ3 endpoint term at t = 0, alpha = omega, beta = omega^2.

Four_N(k) = K(N,k) * omega^k * q^k / ((q;q)_k * (omega^2*q;q)_k)
-/
noncomputable def entry821_fourEndpointTerm (q : ℂ) (N k : ℕ) : ℂ :=
  entry821_terminatingCoeff q N k * omega ^ k * q ^ k /
    (RNotes.Upstream.finiteQPoch q q k * RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)

/-- The 8φ7 endpoint term at t = 0, alpha = omega, beta = omega^2.

Eight_N(k) = K(N,k) * q^(k*(k+1)) / ((q;q)_k * (omega^2*q;q)_k * (omega*q;q)_k)
-/
noncomputable def entry821_eightEndpointTerm (q : ℂ) (N k : ℕ) : ℂ :=
  entry821_terminatingCoeff q N k * q ^ (k * (k + 1)) /
    (RNotes.Upstream.finiteQPoch q q k *
     RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
     RNotes.Upstream.finiteQPoch (omega * q) q k)

/-! ### Step 4: The finite endpoint identity -/

/-! #### 4.1 Regularity for the specialized parameters

Following Q8124: the only auxiliary lemma needed is the regularity proof
for the specialized parameters (omega*t, q, omega^2*t, 1/t, t, 1/t).

The pointwise regularity statement is false (e.g., t = q makes (1/t;q)_N = 0).
Instead, we prove regularity holds eventually along any nonzero null sequence.
-/

/-! #### 4.2 Termwise limits using scaled deformation (Q8125 strategy)

Following Q8125: instead of proving regularity for the specialized parameters,
we directly compute the t → 0 limits of the Watson terms using
scaledInverseParameterDeformation. This avoids the problematic 1/t regularity
conditions entirely.

The key rewrite is:
  finiteQPoch (C/t) Q k * t^k = scaledInverseParameterDeformation Q C t k
and at t = 0:
  scaledInverseParameterDeformation Q C 0 k = (-C)^k * Q^(k.choose 2)
-/

/-! ### QUARANTINED: t-deformation machinery (Q8158)

The following code (lines 472-2080) implements a t-deformation approach to prove
the limiting Watson transformation. This approach is mathematically valid but
architecturally wrong for Entry 8.2.1: it embeds a proof-of-a-producer inside
the entry itself, causing the proof surface to explode.

Per Q8158, this code is quarantined and no longer used. The new architecture:
1. Declares entry821_limitingWatson_omega as a single interface theorem (sorry)
2. Proves Entry 8.2.1 from that interface using only algebraic lemmas

The t-deformation code is kept for potential future reuse in a dedicated
WatsonLimit module, but it is not repaired or used for Entry 8.2.1.
-/

/-- The 4φ3 term with specialized parameters, before taking t → 0 limit.

Parameters: (a,q,b,c,d,e) = (omega*t, q, omega^2*t, 1/t, t, 1/t)
-/
noncomputable def entry821_fourPhiTerm_with_t
    (q t : ℂ) (N k : ℕ) : ℂ :=
  watsonStandardFourPhiTerm (omega * t) q (omega ^ 2 * t) (1 / t) t (1 / t) N k

/-- The literal standard Watson coefficient.  This is only the right model
away from the reciprocal endpoint t=0. -/
noncomputable def entry821_eightPhiTerm_standard_with_t
    (q t : ℂ) (N k : ℕ) : ℂ :=
  watsonStandardEightPhiTerm (omega * t) q (omega ^ 2 * t) (1 / t) t (1 / t) N k

/-- Polynomial/homogeneous continuation of the Entry 8.2.1 8phi7 summand.

The two copies of (1/t;q)_k are combined with the t^(2k) in Watson's
series argument before t is allowed to be zero. -/
noncomputable def entry821_homogeneousEightPhiTerm
    (q t : ℂ) (N k : ℕ) : ℂ :=
  (1 - omega * t * q ^ (2 * k)) / (1 - omega * t) *
    ((RNotes.Upstream.finiteQPoch (omega * t) q k *
        RNotes.Upstream.finiteQPoch (omega ^ 2 * t) q k *
        scaledInverseParameterDeformation q 1 t k ^ 2 *
        RNotes.Upstream.finiteQPoch t q k *
        RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k) /
      (RNotes.Upstream.finiteQPoch q q k *
        RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
        RNotes.Upstream.finiteQPoch (omega * t ^ 2 * q) q k *
        RNotes.Upstream.finiteQPoch (omega * q) q k *
        RNotes.Upstream.finiteQPoch (omega * t ^ 2 * q) q k *
        RNotes.Upstream.finiteQPoch (omega * t * q ^ (N + 1)) q k)) *
    q ^ ((N + 2) * k)

/-- This is the function that should be used at and through t=0. -/
noncomputable def entry821_eightPhiTerm_with_t
    (q t : ℂ) (N k : ℕ) : ℂ :=
  entry821_homogeneousEightPhiTerm q t N k

/-- The prefactor with specialized parameters, before taking t → 0 limit.

Parameters: (a,q,d,e) = (omega*t, q, t, 1/t)

The prefactor is: (a*q;q)_N * (a*q/(d*e);q)_N / ((a*q/d;q)_N * (a*q/e;q)_N)
                 = (omega*t*q;q)_N * (omega*t*q;q)_N / ((omega*q;q)_N * (omega*t^2*q;q)_N)
-/
noncomputable def entry821_prefactor_with_t
    (q t : ℂ) (N : ℕ) : ℂ :=
  watsonStandardPrefactor (omega * t) q t (1 / t) N

/-- The homogeneous prefactor for Entry 8.2.1.

This equals entry821_prefactor_with_t for t ≠ 0, and is well-defined at t = 0.

At t = 0, this evaluates to 1/(omega*q;q)_N.
-/
noncomputable def entry821_homogeneousPrefactor
    (q t : ℂ) (N : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (omega * t * q) q N *
    RNotes.Upstream.finiteQPoch (omega * t * q) q N /
  (RNotes.Upstream.finiteQPoch (omega * q) q N *
    RNotes.Upstream.finiteQPoch (omega * t ^ 2 * q) q N)

/-- For t ≠ 0, the standard prefactor equals the homogeneous prefactor. -/
lemma entry821_prefactor_eq_homogeneous
    (q t : ℂ) (ht : t ≠ 0) (N : ℕ) :
    entry821_prefactor_with_t q t N = entry821_homogeneousPrefactor q t N := by
  unfold entry821_prefactor_with_t entry821_homogeneousPrefactor watsonStandardPrefactor
  -- watsonStandardPrefactor (omega*t) q t (1/t) N
  -- = (omega*t*q;q)_N * (omega*t*q/(t*(1/t));q)_N / ((omega*t*q/t;q)_N * (omega*t*q/(1/t);q)_N)
  -- Simplify: t*(1/t) = 1, omega*t*q/t = omega*q, omega*t*q/(1/t) = omega*t^2*q
  have h1 : t * (1 / t) = 1 := by field_simp [ht]
  have h2 : omega * t * q / t = omega * q := by field_simp [ht]
  have h3 : omega * t * q / (1 / t) = omega * t ^ 2 * q := by
    field_simp [ht]
    <;> ring
  rw [h1, h2, h3]
  <;> ring

/-! #### 4.3 The endpoint identity -/

/-! ##### Helper lemmas for scaled deformation limits -/

/-- omega ≠ 0 since omega = exp(2πi/3) and exp is never zero. -/
lemma omega_ne_zero : omega ≠ 0 := by
  rw [omega]
  exact Complex.exp_ne_zero _

/-- omega⁻¹ = omega^2, since omega^3 = 1. -/
lemma entry821_omega_inv : omega⁻¹ = omega ^ 2 := by
  field_simp [omega_ne_zero]
  simpa [pow_succ'] using omega_cubed.symm

/-- The limit of the ratio of scaled deformations that appears in the 4φ3 term. -/
lemma entry821_scaledDeformationRatio_limit
    (q : ℂ) (hq0 : q ≠ 0) (N k : ℕ) :
    (RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation q 1 0 k) /
      (RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation q (q ^ (-N : ℤ) / omega) 0 k) =
      omega ^ k * q ^ (N * k) := by
  have hnum : RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation q 1 0 k =
      (-1 : ℂ) ^ k * q ^ Nat.choose k 2 := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation_at_zero]
  have hden : RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation q (q ^ (-N : ℤ) / omega) 0 k =
      (-(q ^ (-N : ℤ) / omega)) ^ k * q ^ Nat.choose k 2 := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation_at_zero]
  rw [hnum, hden]
  have h1 : (-(q ^ (-N : ℤ) / omega)) ^ k = (-1 : ℂ) ^ k * (q ^ (-N : ℤ) / omega) ^ k := by
    rw [neg_pow]
  rw [h1]
  have h2 : (q ^ (-N : ℤ) / omega) ^ k = q ^ (-N * k : ℤ) / omega ^ k := by
    calc
      (q ^ (-N : ℤ) / omega) ^ k = (q ^ (-N : ℤ)) ^ k / omega ^ k := by rw [div_pow]
      _ = (q ^ k) ^ (-N : ℤ) / omega ^ k := by
        rw [← zpow_natCast (q ^ (-N : ℤ)) k, ← zpow_mul, ← zpow_natCast q k, ← zpow_mul, mul_comm]
      _ = (q ^ (k : ℤ)) ^ (-N : ℤ) / omega ^ k := by
        rw [show (q ^ k) ^ (-N : ℤ) = (q ^ (k : ℤ)) ^ (-N : ℤ) by rw [zpow_natCast]]
      _ = q ^ ((k : ℤ) * (-N : ℤ)) / omega ^ k := by rw [zpow_mul]
      _ = q ^ (-N * k : ℤ) / omega ^ k := by
        rw [show (k : ℤ) * (-N : ℤ) = (-N * k : ℤ) by ring]
  rw [h2]
  have h3 : q ^ (-N * k : ℤ) = (q ^ (N * k))⁻¹ := by
    rw [show (-N * k : ℤ) = -(N * k : ℤ) by ring]
    rw [zpow_neg]
    rw [show (q ^ (N * k : ℤ))⁻¹ = (q ^ (N * k))⁻¹ by
      rw [← zpow_natCast]
      rfl]
  rw [h3]
  have h4 : (-1 : ℂ) ^ k ≠ 0 := by simp
  have h5 : q ^ Nat.choose k 2 ≠ 0 := pow_ne_zero _ hq0
  have h6 : (q ^ (N * k))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hq0)
  have h7 : omega ^ k ≠ 0 := pow_ne_zero _ omega_ne_zero
  field_simp [h4, h5, h6, h7]
  <;> ring_nf

/-! ##### Termwise limits -/

/-- Homogeneous extension of the specialized 4φ3 coefficient.

For t ≠ 0 this equals entry821_fourPhiTerm_with_t.  At t = 0 the
two reciprocal q-Pochhammer scales have already been cancelled, so the
definition records the actual removable-singularity value. -/
noncomputable def entry821_homogeneousFourPhiTerm
    (q t : ℂ) (N k : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k *
      RNotes.Upstream.finiteQPoch t q k *
      scaledInverseParameterDeformation q 1 t k *
      RNotes.Upstream.finiteQPoch (t * q / omega) q k) /
    (RNotes.Upstream.finiteQPochhammer q k *
      RNotes.Upstream.finiteQPoch (q / omega) q k *
      RNotes.Upstream.finiteQPoch (omega * t ^ 2 * q) q k *
      scaledInverseParameterDeformation q (q⁻¹ ^ N / omega) t k) *
    q ^ k

/-- Denominator of the homogeneous 4φ3 term, used for nonvanishing proofs. -/
noncomputable def entry821_homogeneousFourPhiDenominator
    (q t : ℂ) (N k : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPochhammer q k *
    RNotes.Upstream.finiteQPoch (q / omega) q k *
    RNotes.Upstream.finiteQPoch (omega * t ^ 2 * q) q k *
    scaledInverseParameterDeformation q (q⁻¹ ^ N / omega) t k

/-- For t ≠ 0, the standard 4φ3 term equals the homogeneous 4φ3 term. -/
lemma entry821_fourPhiTerm_eq_homogeneous
    (q t : ℂ) (ht : t ≠ 0) (N k : ℕ) :
    entry821_fourPhiTerm_with_t q t N k =
      entry821_homogeneousFourPhiTerm q t N k := by
  have ha : omega * t ≠ 0 :=
    mul_ne_zero omega_ne_zero ht

  have hswap :
      entry821_fourPhiTerm_with_t q t N k =
        watsonStandardFourPhiTerm
          (omega * t) q (omega ^ 2 * t) (1 / t) (1 / t) t N k := by
    unfold entry821_fourPhiTerm_with_t watsonStandardFourPhiTerm
    ring

  have hhom :=
    RNotes.PartII.Chapter03.Entry_3_4_2.watsonStandardFourPhiTerm_eq_homogeneous
      (omega * t) q (omega ^ 2 * t) (1 / t) t t N k ha ht

  have hB :
      omega * t * q / (omega ^ 2 * t) = q / omega := by
    field_simp [omega_ne_zero, ht]

  have hC :
      omega * t * q / (1 / t) = omega * t ^ 2 * q := by
    field_simp [ht]

  have hBC :
      omega * t * q / ((omega ^ 2 * t) * (1 / t)) =
        t * q / omega := by
    field_simp [omega_ne_zero, ht]

  have hV :
      t * q⁻¹ ^ N / (omega * t) = q⁻¹ ^ N / omega := by
    field_simp [omega_ne_zero, ht]

  rw [hswap, hhom]
  unfold RNotes.PartII.Chapter03.Entry_3_4_2.watsonHomogeneousFourPhiTerm
    entry821_homogeneousFourPhiTerm
  rw [hB, hC, hBC, hV]
  ring

/-- The homogeneous 4φ3 denominator is nonzero at t = 0. -/
lemma entry821_homogeneousFourPhiDenominator_zero_ne
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N k : ℕ) :
    entry821_homogeneousFourPhiDenominator q 0 N k ≠ 0 := by
  have hqPoch : RNotes.Upstream.finiteQPoch q q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq k

  have hhammer : RNotes.Upstream.finiteQPochhammer q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hqPoch

  have hqdivNorm : ‖q / omega‖ < 1 := by
    rw [norm_div, omega_norm_one, div_one]
    exact hq

  have hqdiv :
      RNotes.Upstream.finiteQPoch (q / omega) q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q / omega) q hqdivNorm hq k

  have hzero :
      RNotes.Upstream.finiteQPoch (omega * (0 : ℂ) ^ 2 * q) q k ≠ 0 := by
    simp [RNotes.Upstream.finiteQPoch]

  have hC : q⁻¹ ^ N / omega ≠ 0 :=
    div_ne_zero (pow_ne_zero N (inv_ne_zero hq0)) omega_ne_zero

  have hdeform :
      scaledInverseParameterDeformation q (q⁻¹ ^ N / omega) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero
      (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hq0)

  unfold entry821_homogeneousFourPhiDenominator
  simpa using
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero hhammer hqdiv) hzero)
      hdeform

/-- The homogeneous 4φ3 term is continuous at t = 0. -/
lemma continuousAt_entry821_homogeneousFourPhiTerm
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N k : ℕ) :
    ContinuousAt
      (fun t : ℂ => entry821_homogeneousFourPhiTerm q t N k) 0 := by
  have hden :=
    entry821_homogeneousFourPhiDenominator_zero_ne q hq hq0 N k
  unfold entry821_homogeneousFourPhiTerm
  fun_prop
    (disch := simpa [entry821_homogeneousFourPhiDenominator] using hden)

/-- The homogeneous 4φ3 term at t = 0 equals the endpoint term. -/
lemma entry821_homogeneousFourPhiTerm_zero
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N k : ℕ) :
    entry821_homogeneousFourPhiTerm q 0 N k =
      entry821_fourEndpointTerm q N k := by
  -- Use the same orientation that already compiles in
  -- entry821_homogeneousEightPhiTerm_zero_eq.
  have hqinv :
      q ^ (-N : ℤ) = q⁻¹ ^ N := by
    rw [show (-N : ℤ) = -(N : ℤ) by omega,
      zpow_neg, zpow_natCast, inv_pow]

  have hqPoch :
      RNotes.Upstream.finiteQPoch q q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq k

  have hhammerEq :
      RNotes.Upstream.finiteQPoch q q k =
        RNotes.Upstream.finiteQPochhammer q k := by
    simpa only using
      RNotesQseries.qPoch_q_eq_qPochhammer q k

  have hqdivOmega :
      q / omega = omega ^ 2 * q := by
    rw [div_eq_mul_inv, entry821_omega_inv]
    ring

  have hqdivNorm : ‖q / omega‖ < 1 := by
    rw [norm_div, omega_norm_one, div_one]
    exact hq

  have hqdivPoch :
      RNotes.Upstream.finiteQPoch (q / omega) q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one
      (q / omega) q hqdivNorm hq k

  have homega2Poch :
      RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k ≠ 0 := by
    simpa [hqdivOmega] using hqdivPoch

  have hC : q⁻¹ ^ N / omega ≠ 0 :=
    div_ne_zero
      (pow_ne_zero N (inv_ne_zero hq0))
      omega_ne_zero

  have hscaledDen :
      scaledInverseParameterDeformation
          q (q⁻¹ ^ N / omega) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero
      (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hq0)

  have hratio :
      scaledInverseParameterDeformation q 1 0 k /
          scaledInverseParameterDeformation
            q (q⁻¹ ^ N / omega) 0 k =
        omega ^ k * q ^ (N * k) := by
    simpa only [hqinv] using
      entry821_scaledDeformationRatio_limit q hq0 N k

  have hclear :
      scaledInverseParameterDeformation q 1 0 k =
        (omega ^ k * q ^ (N * k)) *
          scaledInverseParameterDeformation
            q (q⁻¹ ^ N / omega) 0 k :=
    (div_eq_iff hscaledDen).mp hratio

  have hzero :
      RNotes.Upstream.finiteQPoch (0 : ℂ) q k = 1 := by
    simp [RNotes.Upstream.finiteQPoch]

  unfold entry821_homogeneousFourPhiTerm
    entry821_fourEndpointTerm entry821_terminatingCoeff

  -- This is a no-op if the local terminatingCoeff has already been
  -- normalized to q⁻¹ ^ N, and rewrites the checked-in zpow form otherwise.
  simp only [hqinv]

  rw [show (0 : ℂ) * q / omega = 0 by ring]
  rw [show omega * (0 : ℂ) ^ 2 * q = 0 by ring]
  simp only [hzero, one_mul, mul_one]

  rw [← hhammerEq, hqdivOmega]
  rw [hclear]

  -- Reassociate to get the common factor in the right position
  have hreassoc :
      RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k *
          ((omega ^ k * q ^ (N * k)) *
            scaledInverseParameterDeformation q (q⁻¹ ^ N / omega) 0 k) =
        (RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k *
            (omega ^ k * q ^ (N * k))) *
          scaledInverseParameterDeformation q (q⁻¹ ^ N / omega) 0 k := by
    ring

  rw [hreassoc]
  rw [mul_div_mul_right _ _ hscaledDen]
  ring

/-- The 4φ3 term limit at t → 0 (homogeneous version).

Following Q8125: use scaledInverseParameterDeformation to rewrite (1/t;q)_k * t^k
before taking the limit. This avoids the singularity at t = 0.

The key computation:
- (1/t;q)_k * t^k → (-1)^k * q^(k.choose 2) as t → 0
- (q^(-N)/(omega*t);q)_k * (omega*t)^k → (-q^(-N)/omega)^k * q^(k.choose 2) as t → 0
- The ratio gives: omega^k * q^(N*k)

Combined with other terms, this yields entry821_fourEndpointTerm.
-/
lemma entry821_fourPhiTerm_homogeneous_limit
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N k : ℕ) :
    ContinuousAt (fun t => entry821_homogeneousFourPhiTerm q t N k) 0 ∧
    entry821_homogeneousFourPhiTerm q 0 N k = entry821_fourEndpointTerm q N k := by
  exact ⟨
    continuousAt_entry821_homogeneousFourPhiTerm q hq hq0 N k,
    entry821_homogeneousFourPhiTerm_zero q hq hq0 N k
  ⟩

/-- The standard 8φ7 term equals the homogeneous 8φ7 term for t ≠ 0. -/
lemma entry821_eightPhiTerm_standard_eq_homogeneous
    (q t : ℂ) (ht : t ≠ 0) (N k : ℕ) :
    entry821_eightPhiTerm_standard_with_t q t N k =
      entry821_homogeneousEightPhiTerm q t N k := by
  have hb0 : omega ^ 2 * t ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 omega_ne_zero) ht

  have hc0 : 1 / t ≠ 0 :=
    one_div_ne_zero ht

  -- The conventional 8φ7 coefficient is symmetric in the c,d,e slots
  -- relevant here.  Put one copy of 1/t in the distinguished d-slot
  -- handled by watsonStandardEightPhiTerm_eq_homogeneous.
  have hswap :
      entry821_eightPhiTerm_standard_with_t q t N k =
        watsonStandardEightPhiTerm
          (omega * t) q (omega ^ 2 * t) (1 / t) (1 / t) t N k := by
    unfold entry821_eightPhiTerm_standard_with_t
      watsonStandardEightPhiTerm
    ring

  -- Homogenize the first reciprocal parameter.
  have hone :=
    RNotes.PartII.Chapter03.Entry_3_4_2.watsonStandardEightPhiTerm_eq_homogeneous
      (omega * t) q (omega ^ 2 * t) (1 / t) t t N k
      hb0 hc0 ht ht

  -- Do NOT divide this equality by t^k.
  -- We will rewrite one deformation backwards instead.
  have hhom :=
    RNotes.PartII.Chapter03.Entry_3_4_2.finitePoch_div_mul_pow_eq_scaledDeformation
      q 1 t ht k
  simp only [one_div] at hhom

  have hb :
      (omega * t) * q / (omega ^ 2 * t) =
        omega ^ 2 * q := by
    calc
      (omega * t) * q / (omega ^ 2 * t)
          = q / omega := by
              field_simp [omega_ne_zero, ht]
      _ = omega ^ 2 * q := by
            rw [div_eq_mul_inv, entry821_omega_inv]
            ring

  have hc :
      (omega * t) * q / (1 / t) =
        omega * t ^ 2 * q := by
    field_simp [ht]
    <;> ring

  have hd :
      (omega * t) * q * t =
        omega * t ^ 2 * q := by
    ring

  have he :
      (omega * t) * q / t =
        omega * q := by
    field_simp [ht]

  -- After the generic bridge one reciprocal parameter has already been
  -- homogenized, so only one factor of t remains in the Watson argument.
  have harg :
      (omega * t) ^ 2 * q ^ (N + 2) /
          ((omega ^ 2 * t) * (1 / t) * t) =
        q ^ (N + 2) * t := by
    field_simp [omega_ne_zero, ht]
    <;> ring

  have hqpow :
      (q ^ (N + 2)) ^ k =
        q ^ ((N + 2) * k) := by
    rw [← pow_mul]

  -- Orient the goal exactly like the already-compiled
  -- Entry_4_2_11_Watson proof: desired homogeneous term = generic
  -- homogeneous term.  Then expanding one deformation with ←hhom supplies
  -- the missing reciprocal Pochhammer together with precisely one t^k.
  symm
  rw [hswap, hone]

  unfold entry821_homogeneousEightPhiTerm
    RNotes.PartII.Chapter03.Entry_3_4_2.watsonHomogeneousEightPhiTerm

  rw [hb, hc, hd, he, harg, mul_pow, hqpow, ← hhom]

  -- At this point every non-polynomial denominator is literally the same
  -- on both sides.  Treat inverses as opaque ring atoms; do not field_simp.
  simp only [one_div, div_eq_mul_inv]
  ring

/-- Convenience bridge to the ..._with_t name. -/
lemma entry821_eightPhiTerm_standard_eq_with_t
    (q t : ℂ) (ht : t ≠ 0) (N k : ℕ) :
    entry821_eightPhiTerm_standard_with_t q t N k =
      entry821_eightPhiTerm_with_t q t N k := by
  simpa [entry821_eightPhiTerm_with_t] using
    entry821_eightPhiTerm_standard_eq_homogeneous q t ht N k

/-- The homogeneous 8φ7 term is continuous at t = 0. -/
lemma entry821_homogeneousEightPhiTerm_continuousAt
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ) :
    ContinuousAt
      (fun t => entry821_homogeneousEightPhiTerm q t N k) 0 := by
  have hqden : RNotes.Upstream.finiteQPoch q q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq k

  have hw2norm : ‖omega ^ 2 * q‖ < 1 := by
    simpa [norm_mul, norm_pow, omega_norm_one] using hq
  have hw2den :
      RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one
      (omega ^ 2 * q) q hw2norm hq k

  have hwnorm : ‖omega * q‖ < 1 := by
    simpa [norm_mul, omega_norm_one] using hq
  have hwden :
      RNotes.Upstream.finiteQPoch (omega * q) q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one
      (omega * q) q hwnorm hq k

  have hzero : RNotes.Upstream.finiteQPoch (0 : ℂ) q k = 1 := by
    simp [RNotes.Upstream.finiteQPoch]

  have hzero_ne_zero : RNotes.Upstream.finiteQPoch (0 : ℂ) q k ≠ 0 := by
    rw [hzero]
    norm_num

  have hzero2_ne_zero : RNotes.Upstream.finiteQPoch (omega * (0 : ℂ) * q ^ (N + 1)) q k ≠ 0 := by
    simp [RNotes.Upstream.finiteQPoch]
    <;> ring_nf
    <;> norm_num

  -- The denominator at t=0 is nonzero
  have hdenom_nonzero :
      RNotes.Upstream.finiteQPoch q q k *
          RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
          RNotes.Upstream.finiteQPoch (omega * (0 : ℂ) ^ 2 * q) q k *
          RNotes.Upstream.finiteQPoch (omega * q) q k *
          RNotes.Upstream.finiteQPoch (omega * (0 : ℂ) ^ 2 * q) q k *
          RNotes.Upstream.finiteQPoch (omega * (0 : ℂ) * q ^ (N + 1)) q k ≠ 0 := by
    have h0 : RNotes.Upstream.finiteQPoch (omega * (0 : ℂ) ^ 2 * q) q k = 1 := by
      simp [RNotes.Upstream.finiteQPoch]
    rw [h0]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hqden hw2den)
      one_ne_zero) hwden) one_ne_zero) hzero2_ne_zero

  unfold entry821_homogeneousEightPhiTerm
  fun_prop (disch := simpa using hdenom_nonzero)

/-- The homogeneous 8φ7 term at t = 0 equals the endpoint term. -/
lemma entry821_homogeneousEightPhiTerm_zero_eq
    (q : ℂ) (hq0 : q ≠ 0) (N k : ℕ) :
    entry821_homogeneousEightPhiTerm q 0 N k =
      entry821_eightEndpointTerm q N k := by
  have hzero : RNotes.Upstream.finiteQPoch (0 : ℂ) q k = 1 := by
    simp [RNotes.Upstream.finiteQPoch]

  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul]
    norm_num [show k * 2 = 2 * k by omega]

  have hdeformSq :
      scaledInverseParameterDeformation q 1 0 k ^ 2 =
        q ^ (2 * Nat.choose k 2) := by
    rw [scaledInverseParameterDeformation_at_zero]
    rw [mul_pow, hsign, one_mul, ← pow_mul]
    congr 1
    omega

  have hqinv :
      q ^ (-N : ℤ) = q⁻¹ ^ N := by
    rw [show (-N : ℤ) = -(N : ℤ) by omega,
      zpow_neg, zpow_natCast, inv_pow]

  have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ k * (k - 1) := by
      apply Nat.dvd_of_mod_eq_zero
      have : k * (k - 1) % 2 = 0 := by
        have : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases this with (h | h)
        · simp [h, Nat.mul_mod, Nat.mod_eq_of_lt]
          <;> omega
        · simp [h, Nat.mul_mod, Nat.mod_eq_of_lt]
          <;> omega
      exact this
    rw [show 2 * (k * (k - 1) / 2) = k * (k - 1) by
      rw [Nat.mul_div_cancel' hdiv]]
    cases k with
    | zero => simp
    | succ k =>
      simp [Nat.succ_eq_add_one, pow_two, mul_add, add_mul, Nat.mul_sub_left_distrib]
      <;> ring_nf
      <;> omega

  have hexp :
      2 * Nat.choose k 2 + (N + 2) * k =
        N * k + k * (k + 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ k * (k - 1) := by
      apply Nat.dvd_of_mod_eq_zero
      have : k * (k - 1) % 2 = 0 := by
        have : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases this with (h | h)
        · simp [h, Nat.mul_mod, Nat.mod_eq_of_lt]
          <;> omega
        · simp [h, Nat.mul_mod, Nat.mod_eq_of_lt]
          <;> omega
      exact this
    rw [show 2 * (k * (k - 1) / 2) = k * (k - 1) by
      rw [Nat.mul_div_cancel' hdiv]]
    cases k with
    | zero => simp
    | succ k =>
      simp [Nat.succ_eq_add_one, pow_two, mul_add, add_mul, Nat.mul_sub_left_distrib]
      <;> ring_nf
      <;> omega

  have hpower :
      q ^ (2 * Nat.choose k 2) * q ^ ((N + 2) * k) =
        q ^ (N * k) * q ^ (k * (k + 1)) := by
    calc
      q ^ (2 * Nat.choose k 2) * q ^ ((N + 2) * k) =
          q ^ (2 * Nat.choose k 2 + (N + 2) * k) := by
            rw [pow_add]
      _ = q ^ (N * k + k * (k + 1)) := by
            rw [hexp]
      _ = q ^ (N * k) * q ^ (k * (k + 1)) := by
            rw [pow_add]

  have hnum :
      RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k *
          scaledInverseParameterDeformation q 1 0 k ^ 2 *
          q ^ ((N + 2) * k) =
        (RNotes.Upstream.finiteQPoch (q ^ (-N : ℤ)) q k *
            q ^ (N * k)) *
          q ^ (k * (k + 1)) := by
    rw [hdeformSq, ← hqinv]
    calc
      RNotes.Upstream.finiteQPoch (q ^ (-N : ℤ)) q k *
            q ^ (2 * Nat.choose k 2) * q ^ ((N + 2) * k) =
          RNotes.Upstream.finiteQPoch (q ^ (-N : ℤ)) q k *
            (q ^ (2 * Nat.choose k 2) * q ^ ((N + 2) * k)) := by
              ring
      _ = RNotes.Upstream.finiteQPoch (q ^ (-N : ℤ)) q k *
            (q ^ (N * k) * q ^ (k * (k + 1))) := by
              rw [hpower]
      _ = (RNotes.Upstream.finiteQPoch (q ^ (-N : ℤ)) q k *
              q ^ (N * k)) *
            q ^ (k * (k + 1)) := by
              ring

  calc
    entry821_homogeneousEightPhiTerm q 0 N k =
        (RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k *
            scaledInverseParameterDeformation q 1 0 k ^ 2 *
            q ^ ((N + 2) * k)) /
          (RNotes.Upstream.finiteQPoch q q k *
            RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
            RNotes.Upstream.finiteQPoch (omega * q) q k) := by
              unfold entry821_homogeneousEightPhiTerm
              simp [hzero]
              ring
    _ =
        ((RNotes.Upstream.finiteQPoch (q ^ (-N : ℤ)) q k *
            q ^ (N * k)) *
          q ^ (k * (k + 1))) /
          (RNotes.Upstream.finiteQPoch q q k *
            RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
            RNotes.Upstream.finiteQPoch (omega * q) q k) := by
              rw [hnum]
    _ = entry821_eightEndpointTerm q N k := by
          unfold entry821_eightEndpointTerm entry821_terminatingCoeff
          rfl

/-- The 8φ7 term limit at t → 0.
-/
lemma entry821_eightPhiTerm_limit
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N k : ℕ) :
    ContinuousAt (fun t => entry821_eightPhiTerm_with_t q t N k) 0 ∧
    entry821_eightPhiTerm_with_t q 0 N k = entry821_eightEndpointTerm q N k := by
  constructor
  · simpa [entry821_eightPhiTerm_with_t] using
      entry821_homogeneousEightPhiTerm_continuousAt q hq N k
  · simpa [entry821_eightPhiTerm_with_t] using
      entry821_homogeneousEightPhiTerm_zero_eq q hq0 N k

/-- The prefactor limit at t → 0.

With parameters (a,q,d,e) = (omega*t, q, t, 1/t):
watsonStandardPrefactor = (a*q;q)_N * (a*q/(d*e);q)_N / ((a*q/d;q)_N * (a*q/e;q)_N)

Computing the specialized parameters:
- a*q = omega*t*q
- a*q/(d*e) = omega*t*q/(t*1/t) = omega*t*q
- a*q/d = omega*t*q/t = omega*q
- a*q/e = omega*t*q/(1/t) = omega*t^2*q

So: prefactor = (omega*t*q;q)_N^2 / ((omega*q;q)_N * (omega*t^2*q;q)_N)

As t → 0:
- (omega*t*q;q)_N → 1 (each factor (1-omega*t*q^(r+1)) → 1)
- (omega*t^2*q;q)_N → 1
- (omega*q;q)_N stays as is

Limit = 1/(omega*q;q)_N.

Note: entry821_prefactor_with_t q 0 N is not well-defined in the usual sense
because it uses 1/0 = 0 in Lean's totalized division. Instead, we prove that
the limit as t → 0 equals 1/(omega*q;q)_N.

The homogeneous prefactor is continuous at t = 0 and equals the prefactor for t ≠ 0.
-/
lemma entry821_prefactor_limit
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    Tendsto (fun t => entry821_prefactor_with_t q t N) (𝓝[≠] 0)
      (𝓝 (1 / RNotes.Upstream.finiteQPoch (omega * q) q N)) := by
  -- The homogeneous prefactor at t = 0 is 1/(omega*q;q)_N
  have h_hom_val : entry821_homogeneousPrefactor q 0 N = 1 / RNotes.Upstream.finiteQPoch (omega * q) q N := by
    unfold entry821_homogeneousPrefactor
    have h1 : RNotes.Upstream.finiteQPoch (omega * 0 * q) q N = 1 := by
      simp [RNotes.Upstream.finiteQPoch, mul_zero]
    have h2 : RNotes.Upstream.finiteQPoch (omega * 0 ^ 2 * q) q N = 1 := by
      simp [RNotes.Upstream.finiteQPoch, pow_two, mul_zero]
    rw [h1, h2]
    <;> field_simp
    <;> ring
  -- For t ≠ 0, entry821_prefactor_with_t = entry821_homogeneousPrefactor
  have h_eq :
      (fun t => entry821_homogeneousPrefactor q t N) =ᶠ[𝓝[≠] 0]
        (fun t => entry821_prefactor_with_t q t N) := by
    change ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      entry821_homogeneousPrefactor q t N =
        entry821_prefactor_with_t q t N
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := by
      simpa using ht
    exact (entry821_prefactor_eq_homogeneous q t ht0 N).symm
  -- The homogeneous prefactor is continuous at t = 0
  -- (it's a rational function with nonzero denominator)
  have h_cont : ContinuousAt (fun t => entry821_homogeneousPrefactor q t N) 0 := by
    have hden : RNotes.Upstream.finiteQPoch (omega * q) q N ≠ 0 :=
      finiteQPoch_ne_zero_of_norm_lt_one (omega * q) q
        (by simpa [norm_mul, omega_norm_one] using hq) hq N
    have hzero : RNotes.Upstream.finiteQPoch (0 : ℂ) q N = 1 := by
      simp [RNotes.Upstream.finiteQPoch]
    have hdenom_nonzero : RNotes.Upstream.finiteQPoch (omega * q) q N * RNotes.Upstream.finiteQPoch (0 : ℂ) q N ≠ 0 := by
      rw [hzero]
      exact mul_ne_zero hden one_ne_zero
    unfold entry821_homogeneousPrefactor
    fun_prop (disch := simpa using hdenom_nonzero)
  -- Use the eventually equality to transfer the limit
  have h_tendsto_hom : Tendsto (fun t => entry821_homogeneousPrefactor q t N) (𝓝[≠] 0)
      (𝓝 (entry821_homogeneousPrefactor q 0 N)) := by
    apply h_cont.tendsto.mono_left
    exact nhdsWithin_le_nhds
  -- Combine everything
  have h_main : Tendsto (fun t => entry821_prefactor_with_t q t N) (𝓝[≠] 0)
      (𝓝 (entry821_homogeneousPrefactor q 0 N)) := by
    apply Tendsto.congr' _ h_tendsto_hom
    exact h_eq
  rw [h_hom_val] at h_main
  exact h_main

/-- For every fixed terminating radius N, the Entry 8.2.1 Watson
specialization is regular eventually along any nonzero null sequence.

This is the correct replacement for the false pointwise
entry821_watson_regularity statement. -/
lemma entry821_watson_regularity_eventually
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ)
    {u : ℕ → ℂ} (hu : Tendsto u atTop (nhds 0))
    (hu0 : ∀ M, u M ≠ 0) :
    ∀ᶠ M in atTop,
      WatsonFiniteRegular
        (omega * u M) q (omega ^ 2 * u M)
        (1 / u M) (u M) (1 / u M) N := by
  have hqN : RNotes.Upstream.finiteQPoch q q N ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq N

  -- The two static lower parameters have norm < 1.
  have hBnorm : ‖omega * q / (omega ^ 2)‖ < 1 := by
    simpa [norm_div, norm_mul, norm_pow, omega_norm_one] using hq
  have hB :
      RNotes.Upstream.finiteQPoch
        (omega * q / (omega ^ 2)) q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one
      (omega * q / (omega ^ 2)) q hBnorm hq N

  have hDnorm : ‖omega * q‖ < 1 := by
    simpa [norm_mul, omega_norm_one] using hq
  have hD :
      RNotes.Upstream.finiteQPoch (omega * q) q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one
      (omega * q) q hDnorm hq N

  have hu2 : Tendsto (fun M => u M ^ 2) atTop (nhds 0) := by
    simpa using hu.pow 2

  -- 1-a, aq, and the moving upper parameters.
  have h1aEvent :=
    eventually_finiteQPoch_linear_ne_zero hu omega q 1
  have haqEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu (omega * q) q (2 * N + 1)
  have hbEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu (omega ^ 2) q N
  have hrecipEvent :=
    eventually_finiteQPoch_reciprocal_linear_ne_zero
      hu hu0 q 1 1 hq0 one_ne_zero one_ne_zero N
  have hdEvent :=
    eventually_finiteQPoch_linear_ne_zero hu 1 q N

  -- a*q/(1/u) = (omega*q) * u^2.
  have hceEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu2 (omega * q) q N

  -- The two balanced parameters are linear in u.
  have hbcEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu (omega * q / (omega ^ 2)) q (N + 1)
  have hdeEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu (omega * q) q (N + 1)

  -- d*e*q^{-N}/a = (q^{-N}/omega)/u.
  have htermC : q⁻¹ ^ N / omega ≠ 0 :=
    div_ne_zero (pow_ne_zero N (inv_ne_zero hq0)) omega_ne_zero
  have htermEvent :=
    eventually_finiteQPoch_reciprocal_linear_ne_zero
      hu hu0 q (q⁻¹ ^ N / omega) 1
        hq0 htermC one_ne_zero N

  filter_upwards
      [h1aEvent, haqEvent, hbEvent, hrecipEvent, hdEvent,
        hceEvent, hbcEvent, hdeEvent, htermEvent] with
      M h1aM haqM hbM hrecipM hdM
        hceM hbcM hdeM htermM

  have h1a : 1 - omega * u M ≠ 0 := by
    simpa [RNotes.Upstream.finiteQPoch] using h1aM

  have haq :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q) q (2 * N + 1) ≠ 0 := by
    rw [show ((omega * u M) * q) = (omega * q) * (u M) by ring] at *
    exact haqM

  have hrecip :
      RNotes.Upstream.finiteQPoch (1 / u M) q N ≠ 0 := by
    simpa using hrecipM

  have hd :
      RNotes.Upstream.finiteQPoch (u M) q N ≠ 0 := by
    simpa using hdM

  have hlowerB :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q / (omega ^ 2 * u M)) q N ≠ 0 := by
    have hparam :
        (omega * u M) * q / (omega ^ 2 * u M) =
          omega * q / (omega ^ 2) := by
      field_simp [omega_ne_zero, hu0 M] <;> ring
    rw [hparam]
    exact hB

  have hlowerC :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q / (1 / u M)) q N ≠ 0 := by
    have hparam :
        (omega * u M) * q / (1 / u M) =
          (omega * q) * (u M ^ 2) := by
      field_simp [hu0 M] <;> ring
    rw [hparam]
    exact hceM

  have hlowerD :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q / u M) q N ≠ 0 := by
    have hparam :
        (omega * u M) * q / u M = omega * q := by
      field_simp [hu0 M]
    rw [hparam]
    exact hD

  have hbalanceBC :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q /
          ((omega ^ 2 * u M) * (1 / u M))) q (N + 1) ≠ 0 := by
    have hparam :
        (omega * u M) * q /
            ((omega ^ 2 * u M) * (1 / u M)) =
          (omega * q / (omega ^ 2)) * u M := by
      field_simp [omega_ne_zero, hu0 M] <;> ring
    rw [hparam]
    exact hbcM

  have hbalanceDE :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q /
          (u M * (1 / u M))) q (N + 1) ≠ 0 := by
    have hparam :
        (omega * u M) * q / (u M * (1 / u M)) =
          (omega * q) * u M := by
      field_simp [hu0 M]
    rw [hparam]
    exact hdeM

  have hterminating :
      RNotes.Upstream.finiteQPoch
        (u M * (1 / u M) * q⁻¹ ^ N / (omega * u M)) q N ≠ 0 := by
    have hparam :
        u M * (1 / u M) * q⁻¹ ^ N / (omega * u M) =
          (q⁻¹ ^ N / omega) / (1 * u M) := by
      field_simp [omega_ne_zero, hu0 M] <;> ring
    rw [hparam]
    exact htermM

  refine
    { scalars := ⟨
        mul_ne_zero omega_ne_zero (hu0 M),
        hq0,
        mul_ne_zero (pow_ne_zero 2 omega_ne_zero) (hu0 M),
        one_div_ne_zero (hu0 M),
        hu0 M,
        one_div_ne_zero (hu0 M),
        h1a⟩
      qN := hqN
      aq2N1 := haq
      upperN := ⟨hbM, hrecip, hd, hrecip⟩
      lowerN := ⟨hlowerB, hlowerC, hlowerD, hlowerC⟩
      balanceN1 := ⟨hbalanceBC, hbalanceDE⟩
      terminatingFourN := hterminating }

/-- The finite Watson endpoint identity at t = 0, alpha = omega, beta = omega^2.

sum_{k=0}^N Eight_N(k) = 1/(omega*q;q)_N * sum_{k=0}^N Four_N(k)

This is proved by:
1. Using finiteWatsonStandardIdentity_of_regular with (omega*t, q, omega^2*t, 1/t, t, 1/t)
2. Taking t → 0 limit using the termwise continuity lemmas above

See Q8124/Q8125 for the detailed strategy.
-/
theorem entry821_finite_watson_endpoint
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), entry821_eightEndpointTerm q N k) =
      (1 / RNotes.Upstream.finiteQPoch (omega * q) q N) *
      (∑ k ∈ Finset.range (N + 1), entry821_fourEndpointTerm q N k) := by
  -- Canonical nonzero path to the reciprocal endpoint.
  let u : ℕ → ℂ := fun M => q ^ (M + 1)

  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_add_atTop_nat 1)

  have hu0 : ∀ M, u M ≠ 0 :=
    fun M => pow_ne_zero _ hq0

  have hreg :=
    entry821_watson_regularity_eventually q hq hq0 N hu hu0

  -- Watson's ordinary finite identity holds eventually on the path.
  -- Rewrite its standard 8phi7/4phi3 coefficients to the homogeneous
  -- continuations before taking M -> infinity.
  have heq : ∀ᶠ M in atTop,
      (∑ k ∈ Finset.range (N + 1),
        entry821_eightPhiTerm_with_t q (u M) N k) =
        entry821_prefactor_with_t q (u M) N *
          (∑ k ∈ Finset.range (N + 1),
            entry821_homogeneousFourPhiTerm q (u M) N k) := by
    filter_upwards [hreg] with M hM

    have hwatson :=
      finiteWatsonStandardIdentity_of_regular
        (omega * u M) q (omega ^ 2 * u M)
        (1 / u M) (u M) (1 / u M) N hM

    calc
      (∑ k ∈ Finset.range (N + 1),
          entry821_eightPhiTerm_with_t q (u M) N k) =
          ∑ k ∈ Finset.range (N + 1),
            entry821_eightPhiTerm_standard_with_t q (u M) N k := by
        apply Finset.sum_congr rfl
        intro k _hk
        exact
          (entry821_eightPhiTerm_standard_eq_with_t
            q (u M) (hu0 M) N k).symm

      _ =
          entry821_prefactor_with_t q (u M) N *
            (∑ k ∈ Finset.range (N + 1),
              entry821_fourPhiTerm_with_t q (u M) N k) := by
        simpa only [
          entry821_eightPhiTerm_standard_with_t,
          entry821_prefactor_with_t,
          entry821_fourPhiTerm_with_t
        ] using hwatson

      _ =
          entry821_prefactor_with_t q (u M) N *
            (∑ k ∈ Finset.range (N + 1),
              entry821_homogeneousFourPhiTerm q (u M) N k) := by
        congr 1
        apply Finset.sum_congr rfl
        intro k _hk
        exact
          entry821_fourPhiTerm_eq_homogeneous
            q (u M) (hu0 M) N k

  -- Left finite sum: termwise continuity, then identify the value at zero.
  have hleftCont : ContinuousAt
      (fun t : ℂ =>
        ∑ k ∈ Finset.range (N + 1),
          entry821_eightPhiTerm_with_t q t N k) 0 := by
    apply continuousAt_finset_sum
    intro k _hk
    exact (entry821_eightPhiTerm_limit q hq hq0 N k).1

  have hleft0 :
      (∑ k ∈ Finset.range (N + 1),
          entry821_eightPhiTerm_with_t q 0 N k) =
        ∑ k ∈ Finset.range (N + 1),
          entry821_eightEndpointTerm q N k := by
    apply Finset.sum_congr rfl
    intro k _hk
    exact (entry821_eightPhiTerm_limit q hq hq0 N k).2

  have hleft := hleftCont.tendsto.comp hu
  rw [hleft0] at hleft

  -- Homogeneous 4phi3 finite sum: same argument.
  have hfourCont : ContinuousAt
      (fun t : ℂ =>
        ∑ k ∈ Finset.range (N + 1),
          entry821_homogeneousFourPhiTerm q t N k) 0 := by
    apply continuousAt_finset_sum
    intro k _hk
    exact
      (entry821_fourPhiTerm_homogeneous_limit q hq hq0 N k).1

  have hfour0 :
      (∑ k ∈ Finset.range (N + 1),
          entry821_homogeneousFourPhiTerm q 0 N k) =
        ∑ k ∈ Finset.range (N + 1),
          entry821_fourEndpointTerm q N k := by
    apply Finset.sum_congr rfl
    intro k _hk
    exact
      (entry821_fourPhiTerm_homogeneous_limit q hq hq0 N k).2

  have hfour := hfourCont.tendsto.comp hu
  rw [hfour0] at hfour

  -- entry821_prefactor_limit is a punctured-neighborhood limit.
  -- The chosen path tends to zero and never equals zero.
  have huWithin : Tendsto u atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hu, ?_⟩
    exact Eventually.of_forall fun M => by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hu0 M

  have hpref :=
    (entry821_prefactor_limit q hq hq0 N).comp huWithin

  -- Both sides of the eventual Watson equality now have their endpoint
  -- limits; uniqueness of limits gives exactly the desired identity.
  exact tendsto_nhds_unique hleft
    ((hpref.mul hfour).congr' (heq.mono fun _ h => h.symm))

/-! ### Step 5: The N → ∞ limit -/

/-- For N ≥ k, the cutoff coefficient equals the shifted finite q-Pochhammer.

entry821_cutoffCoeff q N k = (q^(N-k+1);q)_k when N ≥ k.
-/
lemma entry821_cutoffCoeff_eq_shifted_qPoch
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ) (hk : k ≤ N) :
    entry821_cutoffCoeff q N k = RNotes.Upstream.finiteQPoch (q ^ (N - k + 1)) q k := by
  unfold entry821_cutoffCoeff
  simp [hk]
  -- (q;q)_N / (q;q)_(N-k) = (q^(N-k+1);q)_k
  -- This is the q-Pochhammer shift identity
  -- First prove that (q;q)_(N-k) ≠ 0 when |q| < 1
  have hdenom : RNotes.Upstream.finiteQPoch q q (N - k) ≠ 0 := by
    apply finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (N - k)
  -- Simplify q * q^(N-k) = q^(N-k+1)
  have hpow : q * q ^ (N - k) = q ^ (N - k + 1) := by
    ring_nf
  -- Use the shift identity directly
  have hsplit : RNotes.Upstream.finiteQPoch q q N =
      RNotes.Upstream.finiteQPoch q q (N - k) * RNotes.Upstream.finiteQPoch (q ^ (N - k + 1)) q k := by
    calc
      RNotes.Upstream.finiteQPoch q q N =
          RNotes.Upstream.finiteQPoch q q ((N - k) + k) := by
        rw [Nat.sub_add_cancel hk]
      _ = RNotes.Upstream.finiteQPoch q q (N - k) *
          RNotes.Upstream.finiteQPoch (q * q ^ (N - k)) q k := by
        rw [RNotes.finiteQPoch_add]
      _ = RNotes.Upstream.finiteQPoch q q (N - k) *
          RNotes.Upstream.finiteQPoch (q ^ (N - k + 1)) q k := by
        rw [show RNotes.Upstream.finiteQPoch (q * q ^ (N - k)) q k =
              RNotes.Upstream.finiteQPoch (q ^ (N - k + 1)) q k by
          rw [hpow]]
  -- Convert RNotesQseries.qPochhammer to RNotes.Upstream.finiteQPoch
  -- finiteQPoch q q n = qPoch q q n = qPochhammer q n
  have hconv1 : RNotesQseries.qPochhammer q N = RNotes.Upstream.finiteQPoch q q N := by
    rw [← RNotesQseries.qPoch_q_eq_qPochhammer q N, RNotes.Upstream.finiteQPoch]
  have hconv2 : RNotesQseries.qPochhammer q (N - k) = RNotes.Upstream.finiteQPoch q q (N - k) := by
    rw [← RNotesQseries.qPoch_q_eq_qPochhammer q (N - k), RNotes.Upstream.finiteQPoch]
  rw [hconv1, hconv2]
  -- Now simplify using hsplit
  rw [hsplit]
  rw [mul_div_assoc]
  field_simp [hdenom]

/-- The cutoff coefficient tends to 1 as N → ∞ for fixed k. -/
theorem entry821_cutoff_tendsto_one
    (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun N => entry821_cutoffCoeff q N k) Filter.atTop (nhds 1) := by
  -- For N ≥ k, R(N,k) = (q^(N-k+1);q)_k
  -- As N → ∞, q^(N-k+1) → 0, so (q^(N-k+1);q)_k → 1
  -- The key observation is that for fixed k, (q^(N-k+1);q)_k is a finite product
  -- of terms (1 - q^(N-k+1+i)) for i < k. As N → ∞, each q^(N-k+1+i) → 0,
  -- so each term → 1, and the product → 1.
  have h_eventually : ∀ᶠ N in Filter.atTop, k ≤ N := by
    exact Filter.eventually_ge_atTop k
  -- For N ≥ k, we have entry821_cutoffCoeff q N k = (q^(N-k+1);q)_k
  -- We need to show this tends to 1 as N → ∞
  -- The finiteQPoch (q^(N-k+1);q)_k = ∏_{i=0}^{k-1} (1 - q^(N-k+1+i))
  -- As N → ∞, each q^(N-k+1+i) → 0, so each factor → 1
  have h_tendsto : Filter.Tendsto (fun N => RNotes.Upstream.finiteQPoch (q ^ (N - k + 1)) q k)
      Filter.atTop (nhds 1) := by
    -- Use the fact that finiteQPoch a q k is continuous in a
    -- and q^(N-k+1) → 0 as N → ∞
    -- Use the pre-existing lemma for continuity of finiteQPoch in its first parameter
    have hcont : Continuous (fun a : ℂ => RNotes.Upstream.finiteQPoch a q k) :=
      RNotes.PartII.Chapter03.Entry_3_4_2.continuous_finiteQPoch_parameter q k
    -- q^(N-k+1) → 0 as N → ∞
    have hqpow_tendsto : Filter.Tendsto (fun N => q ^ (N - k + 1)) Filter.atTop (nhds 0) := by
      -- |q| < 1, so q^n → 0 as n → ∞
      have hqpow : Filter.Tendsto (fun n => q ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
      -- N - k + 1 → ∞ as N → ∞
      have hsub : Filter.Tendsto (fun N => N - k + 1) Filter.atTop Filter.atTop := by
        -- First prove that (fun N => N - k + 1) = (fun N => (N - k) + 1)
        have heq : (fun N => N - k + 1) = (fun N => (N - k) + 1) := by
          funext N
          ring
        rw [heq]
        -- N - k → ∞, then (N - k) + 1 → ∞
        exact (Filter.tendsto_add_atTop_nat 1).comp (Filter.tendsto_sub_atTop_nat k)
      exact hqpow.comp hsub
    -- Therefore, finiteQPoch(q^(N-k+1), q, k) → finiteQPoch(0, q, k) = 1
    have hzero : RNotes.Upstream.finiteQPoch (0 : ℂ) q k = 1 := by
      unfold RNotes.Upstream.finiteQPoch
      simp
    have := hcont.continuousAt.tendsto.comp hqpow_tendsto
    first | exact this | (have hsimpa_aux := this; simp [hzero] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := this; simp [hzero] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta hzero; simpa [hzero] using this) | simpa [hzero] using this
  -- Combine with the eventually equality
  have h_eq_eventually :
      (fun N => RNotes.Upstream.finiteQPoch (q ^ (N - k + 1)) q k) =ᶠ[Filter.atTop]
        (fun N => entry821_cutoffCoeff q N k) := by
    filter_upwards [h_eventually] with N hN
    exact (entry821_cutoffCoeff_eq_shifted_qPoch q hq N k hN).symm
  -- Use Tendsto.congr' to combine
  have h_main : Filter.Tendsto (fun N => entry821_cutoffCoeff q N k) Filter.atTop (nhds 1) :=
    Filter.Tendsto.congr' h_eq_eventually h_tendsto
  exact h_main

/-- The 4φ3 series limit equals entry821_lhs. -/
theorem entry821_fourInfiniteSeries_eq_lhs
    (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' k : ℕ, (-omega) ^ k * q ^ (k * (k + 1) / 2) /
      (RNotes.Upstream.finiteQPoch q q k * RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)) =
      entry821_lhs q := by
  -- Use the cubic factorization to show the terms are equal
  have hterm : ∀ k : ℕ,
      (-omega) ^ k * q ^ (k * (k + 1) / 2) /
        (RNotes.Upstream.finiteQPoch q q k * RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k) =
      entry821_lhs_term q k := by
    intro k
    unfold entry821_lhs_term
    -- First convert LHS to use qPoch
    have hLHS : (-omega) ^ k * q ^ (k * (k + 1) / 2) /
        (RNotes.Upstream.finiteQPoch q q k * RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k) =
        (-omega) ^ k * q ^ (k * (k + 1) / 2) / (qPoch q q k * qPoch (omega ^ 2 * q) q k) := by
      rw [qPoch_eq_finiteQPoch, qPoch_eq_finiteQPoch]
    rw [hLHS]
    -- Use finite_cubic_qPoch_factorization to rewrite the denominator
    have hfactor : qPoch (q ^ 3) (q ^ 3) k =
        qPoch q q k * qPoch (omega * q) q k * qPoch (omega ^ 2 * q) q k := by
      -- Prove the factorization directly
      unfold qPoch
      calc
        (∏ i ∈ Finset.range k, (1 - q ^ 3 * (q ^ 3) ^ i)) =
          ∏ i ∈ Finset.range k, (1 - (q * q ^ i) ^ 3) := by
            apply Finset.prod_congr rfl
            intro i _
            ring_nf
        _ = ∏ i ∈ Finset.range k,
              ((1 - q * q ^ i) * (1 - omega * q * q ^ i) * (1 - omega ^ 2 * q * q ^ i)) := by
            apply Finset.prod_congr rfl
            intro i _
            rw [cubic_factorization_qpow q i]
        _ = (∏ i ∈ Finset.range k, (1 - q * q ^ i)) *
            (∏ i ∈ Finset.range k, (1 - omega * q * q ^ i)) *
            (∏ i ∈ Finset.range k, (1 - omega ^ 2 * q * q ^ i)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = qPoch q q k * qPoch (omega * q) q k * qPoch (omega ^ 2 * q) q k := by
          simp [qPoch]
    -- Show that (omega*q;q)_k is nonzero
    have hnonzero : qPoch (omega * q) q k ≠ 0 := by
      unfold qPoch
      intro hzero
      have : ∃ j ∈ Finset.range k, (1 : ℂ) - omega * q * q ^ j = 0 := by
        apply Finset.prod_eq_zero_iff.mp hzero
      rcases this with ⟨j, hj, hjzero⟩
      have hnorm : ‖omega * q‖ < 1 := by
        calc
          ‖omega * q‖ = ‖omega‖ * ‖q‖ := by rw [norm_mul]
          _ = 1 * ‖q‖ := by rw [omega_norm_one]
          _ = ‖q‖ := by ring
          _ < 1 := hq
      simp [sub_eq_zero] at hjzero
      have : ‖omega * q * q ^ j‖ = 1 := by
        rw [← hjzero]
        norm_num
      have : ‖q‖ ^ j ≤ 1 := by
        apply pow_le_one₀
        · norm_num [norm_nonneg]
        · linarith
      have : ‖omega * q * q ^ j‖ < 1 := by
        calc
          ‖omega * q * q ^ j‖ = ‖omega * q‖ * ‖q‖ ^ j := by rw [norm_mul, norm_pow]
          _ ≤ ‖omega * q‖ * 1 := by gcongr
          _ = ‖omega * q‖ := by ring
          _ < 1 := hnorm
      linarith
    -- Use the factorization and cancel
    rw [hfactor]
    field_simp [hnonzero]
    <;> ring_nf
  -- Apply tsum_congr
  apply tsum_congr
  intro k
  rw [hterm k]

/-- The 8φ7 series limit equals eulerProductSeries(q^3, q^2). -/
theorem entry821_eightInfiniteSeries_eq_eulerProductSeries
    (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' k : ℕ, (-1) ^ k * q ^ (k * (3 * k + 1) / 2) /
      (RNotes.Upstream.finiteQPoch q q k *
       RNotes.Upstream.finiteQPoch (omega * q) q k *
       RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)) =
      RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) (q ^ 2) := by
  -- Show that the terms are equal using the cubic factorization
  have hterm : ∀ k : ℕ,
      (-1) ^ k * q ^ (k * (3 * k + 1) / 2) /
        (RNotes.Upstream.finiteQPoch q q k *
         RNotes.Upstream.finiteQPoch (omega * q) q k *
         RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k) =
      RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm (q ^ 3) (q ^ 2) k := by
    intro k
    unfold RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm
    -- Use the cubic factorization
    have hfactor : qPoch (q ^ 3) (q ^ 3) k =
        qPoch q q k * qPoch (omega * q) q k * qPoch (omega ^ 2 * q) q k :=
      finite_cubic_qPoch_factorization q k
    -- Convert to qPoch
    have hLHS : (-1) ^ k * q ^ (k * (3 * k + 1) / 2) /
        (RNotes.Upstream.finiteQPoch q q k *
         RNotes.Upstream.finiteQPoch (omega * q) q k *
         RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k) =
        (-1) ^ k * q ^ (k * (3 * k + 1) / 2) /
          (qPoch q q k * qPoch (omega * q) q k * qPoch (omega ^ 2 * q) q k) := by
      rw [qPoch_eq_finiteQPoch, qPoch_eq_finiteQPoch, qPoch_eq_finiteQPoch]
    rw [hLHS]
    -- Rewrite the denominator using the factorization
    have hRHS_denom : qPoch q q k * qPoch (omega * q) q k * qPoch (omega ^ 2 * q) q k =
        qPoch (q ^ 3) (q ^ 3) k := by
      rw [← hfactor]
    rw [hRHS_denom]
    -- Convert qPoch to Upstream.finiteQPoch
    rw [qPoch_eq_finiteQPoch]
    -- Show the exponent matches: k*(3k+1)/2 = 2k + 3*k*(k-1)/2
    -- This is the identity: n*(3n+1)/2 = 2n + 3*n*(n-1)/2
    -- Multiply both sides by 2: n*(3n+1) = 4n + 3*n*(n-1)
    -- LHS = 3n^2 + n, RHS = 4n + 3n^2 - 3n = 3n^2 + n. They match!
    have hexp : k * (3 * k + 1) / 2 = 2 * k + 3 * (k * (k - 1) / 2) := by
      -- Use Nat.div_eq_of_eq_mul_left to prove the division equality
      have h1 : 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := by
        -- Prove that k*(3k+1) is divisible by 2
        have : k * (3 * k + 1) % 2 = 0 := by
          have : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases this with (h | h) <;> simp [h, Nat.mul_mod, Nat.add_mod]
          <;> ring_nf
              <;> norm_num
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero this)]
      have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        -- Prove that k*(k-1) is divisible by 2
        have : k * (k - 1) % 2 = 0 := by
          cases k with
          | zero => simp
          | succ k =>
            have : k % 2 = 0 ∨ k % 2 = 1 := by omega
            rcases this with (h | h) <;> simp [h, Nat.mul_mod, Nat.add_mod, Nat.succ_mul]
            <;> ring_nf
              <;> norm_num
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero this)]
      -- Now prove the main identity by multiplying both sides by 2
      have h_main : k * (3 * k + 1) = 2 * (2 * k + 3 * (k * (k - 1) / 2)) := by
        calc
          k * (3 * k + 1) = 3 * k * k + k := by ring
          _ = 3 * k * k + k := by rfl
          _ = 4 * k + 3 * (k * (k - 1)) := by
            cases k with
            | zero => rfl
            | succ k =>
              simp [Nat.mul_succ, Nat.succ_mul]
              ring_nf
              <;> omega
          _ = 2 * (2 * k) + 3 * (k * (k - 1)) := by ring
          _ = 2 * (2 * k) + 3 * (2 * (k * (k - 1) / 2)) := by rw [h2]
          _ = 2 * (2 * k + 3 * (k * (k - 1) / 2)) := by ring
      -- Use Nat.div_eq_of_eq_mul_left to conclude
      rw [← h1]
      omega
    rw [hexp]
    -- Simplify the power
    have hpow : q ^ (2 * k + 3 * (k * (k - 1) / 2)) =
        q ^ (2 * k) * q ^ (3 * (k * (k - 1) / 2)) := by
      rw [pow_add]
    rw [hpow]
    -- Match with eulerProductTerm
    unfold RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular
    have : (q ^ 3) ^ (k * (k - 1) / 2) = q ^ (3 * (k * (k - 1) / 2)) := by
      rw [← pow_mul]
    rw [this]
    simp [pow_mul]
    <;> ring_nf
  -- Apply tsum_congr
  apply tsum_congr
  intro k
  rw [hterm k]

/-! ### Step 5: The limiting Watson interface (8.2.12) specialized to a = ω, b = ω² -/

/-!
This is the key producer theorem that Entry 8.2.1 consumes.

The general limiting Watson transformation (8.2.12) in Andrews-Berndt Part I, p. 203,
states that for |q| < 1 and suitable a, b:

  ∑_{n≥0} (-a)^n q^{n(n+1)/2} (bq;q)_n / ((aq;q)_∞ (q;q)_n (b/a q;q)_n)
    = 1/(aq;q)_∞ * ∑_{n≥0} (-1)^n q^{n(3n+1)/2} / ((q;q)_n (aq;q)_n (b/a q;q)_n)

Specializing to a = ω, b = ω² (so b/a = ω), we get the interface needed for Entry 8.2.1.

The proof of this theorem requires taking limits in the terminating Watson transformation
(8.2.11). This is a nontrivial analytic argument that is quarantined here as a single
interface theorem. See Q8158 for the architectural rationale.
-/

/-! ### Step 6: The main Watson bridge theorem -/

/-! #### 6.1 Limit terms and cutoff terms for dominated convergence -/

/-- The 4φ3 limit term (independent of N). -/
private noncomputable def entry821_fourLimitTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-omega) ^ k * q ^ (k * (k + 1) / 2) /
    (RNotes.Upstream.finiteQPoch q q k *
      RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)

/-- The 8φ7 limit term (independent of N). -/
private noncomputable def entry821_eightLimitTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k *
      q ^ RNotes.PartII.Chapter04.Entry_4_2_3.sourceExponent k /
    (RNotes.Upstream.finiteQPoch q q k *
      RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
      RNotes.Upstream.finiteQPoch (omega * q) q k)

/-- The 4φ3 cutoff term with the cutoff coefficient. -/
private noncomputable def entry821_fourCutoffTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  entry821_cutoffCoeff q N k * entry821_fourLimitTerm q k

/-- The 8φ7 cutoff term with the cutoff coefficient. -/
private noncomputable def entry821_eightCutoffTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  entry821_cutoffCoeff q N k * entry821_eightLimitTerm q k

/-- The standard terminating parameter, after multiplication by q^(N*k),
is exactly the common zero-extended cutoff coefficient. -/
private lemma entry821_terminatingCoeff_eq_cutoff
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (N k : ℕ) (hk : k ≤ N) :
    entry821_terminatingCoeff q N k =
      (-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
        entry821_cutoffCoeff q N k := by
  have hneg : q ^ (-N : ℤ) = q⁻¹ ^ N := by
    simp [zpow_neg, zpow_natCast, inv_pow]
  have hsolve :=
    RNotes.PartII.Chapter04.Entry_4_2_3.terminatingParameter_solved
      q hq0 hq N k hk
  have hqpow : q ^ (N * k) ≠ 0 :=
    pow_ne_zero _ hq0
  have htail :
      RNotes.Upstream.finiteQPoch q q (N - k) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (N - k)
  unfold entry821_terminatingCoeff entry821_cutoffCoeff
  rw [if_pos hk, hneg, hsolve]
  field_simp [hqpow, htail]

/-- The 4φ3 endpoint term equals the cutoff term for k ≤ N. -/
private lemma entry821_fourEndpointTerm_eq_cutoffTerm
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (N k : ℕ) (hk : k ≤ N) :
    entry821_fourEndpointTerm q N k =
      entry821_fourCutoffTerm q N k := by
  unfold entry821_fourEndpointTerm entry821_fourCutoffTerm
    entry821_fourLimitTerm
  rw [entry821_terminatingCoeff_eq_cutoff q hq hq0 N k hk]
  rw [RNotes.forward_triangular_eq_choose_add, pow_add, neg_pow]
  ring

/-- The 8φ7 endpoint term equals the cutoff term for k ≤ N. -/
private lemma entry821_eightEndpointTerm_eq_cutoffTerm
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (N k : ℕ) (hk : k ≤ N) :
    entry821_eightEndpointTerm q N k =
      entry821_eightCutoffTerm q N k := by
  unfold entry821_eightEndpointTerm entry821_eightCutoffTerm
    entry821_eightLimitTerm
  rw [entry821_terminatingCoeff_eq_cutoff q hq hq0 N k hk]
  unfold RNotes.PartII.Chapter04.Entry_4_2_3.sourceExponent
  rw [RNotesQseries.two_mul_triangular, pow_add]
  ring

/-! #### 6.2 Uniform bounds for dominated convergence -/

/-- Uniform bound in both N and k for the common cutoff coefficient. -/
private theorem entry821_exists_cutoffCoeff_norm_bound
    (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N k : ℕ, ‖entry821_cutoffCoeff q N k‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      q q hq
  have hInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨C₁, hC₁⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hInf
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hC₁ 0)
  refine ⟨C₀ * C₁, mul_nonneg hC₀0 hC₁0, fun N k => ?_⟩
  unfold entry821_cutoffCoeff
  split_ifs
  · rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul (hC₀ N) (hC₁ (N - k))
      (norm_nonneg _) hC₀0
  · simpa using mul_nonneg hC₀0 hC₁0

/-- The 4φ3 limit term series is summable. -/
private theorem entry821_fourLimitTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (entry821_fourLimitTerm q) := by
  have hω2q : ‖omega ^ 2 * q‖ < 1 := by
    simpa [norm_mul, norm_pow, omega_norm_one] using hq
  have hqInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hω2Inf :
      qPochhammerInfinity (omega ^ 2 * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (omega ^ 2 * q) q hω2q hq
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hqInf
  obtain ⟨C₂, hC₂⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (omega ^ 2 * q) q hq hω2Inf
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q 0)⁻¹).trans
        (hC₂ 0)
  have hmajor :
      Summable (fun k : ℕ =>
        (Cq * C₂) * ‖q‖ ^ (k * (k + 1) / 2)) :=
    (triangular_power_summable q hq).mul_left (Cq * C₂)
  apply hmajor.of_norm_bounded
  intro k
  have hden :
      ‖(RNotes.Upstream.finiteQPoch q q k)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)⁻¹‖
        ≤ Cq * C₂ := by
    exact mul_le_mul (hCq k) (hC₂ k)
      (norm_nonneg _) hCq0
  simp only [entry821_fourLimitTerm, div_eq_mul_inv, mul_inv,
    norm_mul, norm_pow, norm_neg, omega_norm_one, one_pow, one_mul]
  calc
    _ = ‖q‖ ^ (k * (k + 1) / 2) *
        (‖(RNotes.Upstream.finiteQPoch q q k)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)⁻¹‖) := by
        ring
    _ ≤ ‖q‖ ^ (k * (k + 1) / 2) * (Cq * C₂) :=
      mul_le_mul_of_nonneg_left hden
        (pow_nonneg (norm_nonneg q) _)
    _ = (Cq * C₂) * ‖q‖ ^ (k * (k + 1) / 2) := by
      ring

/-- The 8φ7 limit term series is summable. -/
private theorem entry821_eightLimitTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (entry821_eightLimitTerm q) := by
  have hωq : ‖omega * q‖ < 1 := by
    simpa [norm_mul, omega_norm_one] using hq
  have hω2q : ‖omega ^ 2 * q‖ < 1 := by
    simpa [norm_mul, norm_pow, omega_norm_one] using hq
  have hqInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hωInf :
      qPochhammerInfinity (omega * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (omega * q) q hωq hq
  have hω2Inf :
      qPochhammerInfinity (omega ^ 2 * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (omega ^ 2 * q) q hω2q hq
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hqInf
  obtain ⟨C₂, hC₂⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (omega ^ 2 * q) q hq hω2Inf
  obtain ⟨C₁, hC₁⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (omega * q) q hq hωInf
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q 0)⁻¹).trans
        (hC₂ 0)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (omega * q) q 0)⁻¹).trans
        (hC₁ 0)
  have hmajor :
      Summable (fun k : ℕ =>
        (Cq * C₂ * C₁) * ‖q‖ ^ (k * (k + 1) / 2)) :=
    (triangular_power_summable q hq).mul_left (Cq * C₂ * C₁)
  apply hmajor.of_norm_bounded
  intro k
  have hexp :
      k * (k + 1) / 2 ≤
        RNotes.PartII.Chapter04.Entry_4_2_3.sourceExponent k := by
    change RNotesQseries.triangular k ≤
      RNotes.PartII.Chapter04.Entry_4_2_3.sourceExponent k
    unfold RNotes.PartII.Chapter04.Entry_4_2_3.sourceExponent
    omega
  have hpow :
      ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_2_3.sourceExponent k
        ≤ ‖q‖ ^ (k * (k + 1) / 2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  have hden₀ :
      ‖(RNotes.Upstream.finiteQPoch q q k)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)⁻¹‖
        ≤ Cq * C₂ := by
    exact mul_le_mul (hCq k) (hC₂ k)
      (norm_nonneg _) hCq0
  have hden :
      (‖(RNotes.Upstream.finiteQPoch q q k)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)⁻¹‖) *
          ‖(RNotes.Upstream.finiteQPoch (omega * q) q k)⁻¹‖
        ≤ (Cq * C₂) * C₁ := by
    exact mul_le_mul hden₀ (hC₁ k)
      (norm_nonneg _) (mul_nonneg hCq0 hC₂0)
  simp only [entry821_eightLimitTerm, div_eq_mul_inv, mul_inv,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ =
        ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_2_3.sourceExponent k *
          ((‖(RNotes.Upstream.finiteQPoch q q k)⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)⁻¹‖) *
            ‖(RNotes.Upstream.finiteQPoch (omega * q) q k)⁻¹‖) := by
      ring
    _ ≤ ‖q‖ ^ (k * (k + 1) / 2) * ((Cq * C₂) * C₁) :=
      mul_le_mul hpow hden (by positivity) (by positivity)
    _ = (Cq * C₂ * C₁) * ‖q‖ ^ (k * (k + 1) / 2) := by
      ring

/-! #### 6.3 Pointwise convergence of cutoff terms -/

/-- The 4φ3 cutoff term tends to the limit term for fixed k. -/
private theorem entry821_fourCutoffTerm_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => entry821_fourCutoffTerm q N k)
      atTop (nhds (entry821_fourLimitTerm q k)) := by
  simpa [entry821_fourCutoffTerm] using
    (entry821_cutoff_tendsto_one q hq k).mul_const
      (entry821_fourLimitTerm q k)

/-- The 8φ7 cutoff term tends to the limit term for fixed k. -/
private theorem entry821_eightCutoffTerm_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => entry821_eightCutoffTerm q N k)
      atTop (nhds (entry821_eightLimitTerm q k)) := by
  simpa [entry821_eightCutoffTerm] using
    (entry821_cutoff_tendsto_one q hq k).mul_const
      (entry821_eightLimitTerm q k)

/-! #### 6.4 Dominated convergence for infinite sums -/

/-- The 4φ3 cutoff series tends to the limit series. -/
private theorem entry821_fourCutoffTerm_tsum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, entry821_fourCutoffTerm q N k)
      atTop (nhds (∑' k : ℕ, entry821_fourLimitTerm q k)) := by
  obtain ⟨C, _hC0, hC⟩ :=
    entry821_exists_cutoffCoeff_norm_bound q hq
  have hbound :
      Summable (fun k : ℕ => C * ‖entry821_fourLimitTerm q k‖) :=
    (entry821_fourLimitTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (entry821_fourCutoffTerm_tendsto q hq)
  exact Eventually.of_forall fun N k => by
    rw [entry821_fourCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k) (norm_nonneg _)

/-- The 8φ7 cutoff series tends to the limit series. -/
private theorem entry821_eightCutoffTerm_tsum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, entry821_eightCutoffTerm q N k)
      atTop (nhds (∑' k : ℕ, entry821_eightLimitTerm q k)) := by
  obtain ⟨C, _hC0, hC⟩ :=
    entry821_exists_cutoffCoeff_norm_bound q hq
  have hbound :
      Summable (fun k : ℕ => C * ‖entry821_eightLimitTerm q k‖) :=
    (entry821_eightLimitTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (entry821_eightCutoffTerm_tendsto q hq)
  exact Eventually.of_forall fun N k => by
    rw [entry821_eightCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k) (norm_nonneg _)

/-! #### 6.5 Finite sums equal zero-extended tsums -/

/-- The finite 4φ3 sum equals the zero-extended tsum. -/
private theorem entry821_fourFiniteSum_eq_cutoff_tsum
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), entry821_fourEndpointTerm q N k) =
      ∑' k : ℕ, entry821_fourCutoffTerm q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    exact entry821_fourEndpointTerm_eq_cutoffTerm
      q hq hq0 N k (by
        have := Finset.mem_range.mp hk
        omega)
  · intro k hk
    have hkN : ¬ k ≤ N := by
      intro hle
      exact hk (Finset.mem_range.mpr (by omega))
    simp [entry821_fourCutoffTerm, entry821_cutoffCoeff, hkN]

/-- The finite 8φ7 sum equals the zero-extended tsum. -/
private theorem entry821_eightFiniteSum_eq_cutoff_tsum
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), entry821_eightEndpointTerm q N k) =
      ∑' k : ℕ, entry821_eightCutoffTerm q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    exact entry821_eightEndpointTerm_eq_cutoffTerm
      q hq hq0 N k (by
        have := Finset.mem_range.mp hk
        omega)
  · intro k hk
    have hkN : ¬ k ≤ N := by
      intro hle
      exact hk (Finset.mem_range.mpr (by omega))
    simp [entry821_eightCutoffTerm, entry821_cutoffCoeff, hkN]

/-! #### 6.6 Finite sum limits -/

/-- The finite 4φ3 sum tends to the limit series. -/
private theorem entry821_fourFiniteSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ =>
        ∑ k ∈ Finset.range (N + 1), entry821_fourEndpointTerm q N k)
      atTop (nhds (∑' k : ℕ, entry821_fourLimitTerm q k)) := by
  simpa only [entry821_fourFiniteSum_eq_cutoff_tsum q hq hq0] using
    entry821_fourCutoffTerm_tsum_tendsto q hq

/-- The finite 8φ7 sum tends to the limit series. -/
private theorem entry821_eightFiniteSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ =>
        ∑ k ∈ Finset.range (N + 1), entry821_eightEndpointTerm q N k)
      atTop (nhds (∑' k : ℕ, entry821_eightLimitTerm q k)) := by
  simpa only [entry821_eightFiniteSum_eq_cutoff_tsum q hq hq0] using
    entry821_eightCutoffTerm_tsum_tendsto q hq

/-! #### 6.7 Series identifications -/

/-- The 4φ3 limit series equals entry821_lhs. -/
private theorem entry821_fourLimitSeries_eq_lhs
    (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' k : ℕ, entry821_fourLimitTerm q k) = entry821_lhs q := by
  simpa [entry821_fourLimitTerm] using
    entry821_fourInfiniteSeries_eq_lhs q hq

/-- The 8φ7 limit series equals eulerProductSeries(q^3, q^2). -/
private theorem entry821_eightLimitSeries_eq_eulerProductSeries
    (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' k : ℕ, entry821_eightLimitTerm q k) =
      RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries
        (q ^ 3) (q ^ 2) := by
  calc
    (∑' k : ℕ, entry821_eightLimitTerm q k) =
        ∑' k : ℕ,
          (-1 : ℂ) ^ k * q ^ (k * (3 * k + 1) / 2) /
            (RNotes.Upstream.finiteQPoch q q k *
              RNotes.Upstream.finiteQPoch (omega * q) q k *
              RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k) := by
      apply tsum_congr
      intro k
      unfold entry821_eightLimitTerm
      rw [RNotes.PartII.Chapter04.Entry_4_2_3.sourceExponent_eq_printed]
      have hden :
          RNotes.Upstream.finiteQPoch q q k *
                RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
                RNotes.Upstream.finiteQPoch (omega * q) q k =
            RNotes.Upstream.finiteQPoch q q k *
                RNotes.Upstream.finiteQPoch (omega * q) q k *
                RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k := by
        ring
      rw [hden]
    _ =
        RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries
          (q ^ 3) (q ^ 2) :=
      entry821_eightInfiniteSeries_eq_eulerProductSeries q hq

/-! ### Step 6.8 The main Watson bridge theorem (rewritten using the interface) -/

/-! ### The u → 0 deformation limit -/

/-- The limit of scaledInverseParameterDeformation as u → 0. -/
lemma entry821_deformation_u_limit
    (q : ℂ) (k : ℕ) :
    Tendsto (fun u : ℂ => RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation q 1 u k)
      (nhds 0) (nhds ((-1 : ℂ) ^ k * q ^ Nat.choose k 2)) := by
  have h : Tendsto
      (fun u : ℂ => RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation q 1 u k)
      (nhds 0)
      (nhds (RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation q 1 0 k)) :=
    (RNotes.PartII.Chapter03.Entry_3_4_2.continuous_scaledInverseParameterDeformation_parameter
      q 1 k).continuousAt.tendsto
  rw [RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation_at_zero] at h
  exact h

/-! ### Stage A: Sequential u → 0 limit (v fixed) -/

/-- Stage A 8φ7 term: homogeneous in u, with v fixed nonzero. -/
noncomputable def entry821_stageA_uEightTerm
    (q v u : ℂ) (N k : ℕ) : ℂ :=
  (1 - omega * u * q ^ (2 * k)) / (1 - omega * u) *
    ((RNotes.Upstream.finiteQPoch (omega * u) q k *
        RNotes.Upstream.finiteQPoch (omega ^ 2 * u) q k *
        scaledInverseParameterDeformation q 1 u k *
        RNotes.Upstream.finiteQPoch u q k *
        RNotes.Upstream.finiteQPoch (1 / v) q k *
        RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k) /
      (RNotes.Upstream.finiteQPoch q q k *
        RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
        RNotes.Upstream.finiteQPoch (omega * u ^ 2 * q) q k *
        RNotes.Upstream.finiteQPoch (omega * q) q k *
        RNotes.Upstream.finiteQPoch (omega * u * v * q) q k *
        RNotes.Upstream.finiteQPoch (omega * u * q ^ (N + 1)) q k)) *
    (v * q ^ (N + 2)) ^ k

/-- Stage A 4φ3 term: homogeneous in u, with v fixed nonzero. -/
noncomputable def entry821_stageA_uFourTerm
    (q v u : ℂ) (N k : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k *
      RNotes.Upstream.finiteQPoch u q k *
      RNotes.Upstream.finiteQPoch (1 / v) q k *
      RNotes.Upstream.finiteQPoch (omega ^ 2 * u * q) q k) /
    (RNotes.Upstream.finiteQPochhammer q k *
      RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
      RNotes.Upstream.finiteQPoch (omega * u ^ 2 * q) q k *
      RNotes.Upstream.finiteQPoch (q⁻¹ ^ N / (omega * v)) q k) *
    q ^ k

/-- Stage A 8φ7 sum over k = 0..N. -/
noncomputable def entry821_stageA_uEightSum
    (q v u : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), entry821_stageA_uEightTerm q v u N k

/-- Stage A 4φ3 sum over k = 0..N. -/
noncomputable def entry821_stageA_uFourSum
    (q v u : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), entry821_stageA_uFourTerm q v u N k

/-- Stage A prefactor for parameters (omega*u, q, u, 1/v). -/
noncomputable def entry821_stageA_uPrefactor
    (q v u : ℂ) (N : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (omega * u * q) q N *
      RNotes.Upstream.finiteQPoch (omega * v * q) q N /
    (RNotes.Upstream.finiteQPoch (omega * q) q N *
      RNotes.Upstream.finiteQPoch (omega * u * v * q) q N)

/-- Denominator of the Stage A 8φ7 term. -/
noncomputable def entry821_stageA_uEightDenominator
    (q v u : ℂ) (N k : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch q q k *
    RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
    RNotes.Upstream.finiteQPoch (omega * u ^ 2 * q) q k *
    RNotes.Upstream.finiteQPoch (omega * q) q k *
    RNotes.Upstream.finiteQPoch (omega * u * v * q) q k *
    RNotes.Upstream.finiteQPoch (omega * u * q ^ (N + 1)) q k

/-- Denominator of the Stage A 4φ3 term. -/
noncomputable def entry821_stageA_uFourDenominator
    (q v u : ℂ) (N k : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPochhammer q k *
    RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
    RNotes.Upstream.finiteQPoch (omega * u ^ 2 * q) q k *
    RNotes.Upstream.finiteQPoch (q⁻¹ ^ N / (omega * v)) q k

/-- Denominator of the Stage A prefactor. -/
noncomputable def entry821_stageA_uPrefactorDenominator
    (q v u : ℂ) (N : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (omega * q) q N *
    RNotes.Upstream.finiteQPoch (omega * u * v * q) q N

/-- The Stage A 8φ7 term is continuous at u = 0 when its denominator is nonzero. -/
lemma entry821_stageA_uEightTerm_continuousAt
    (q v : ℂ) (hq : ‖q‖ < 1) (hv : v ≠ 0) (N k : ℕ)
    (hden : entry821_stageA_uEightDenominator q v 0 N k ≠ 0) :
    ContinuousAt (fun u : ℂ => entry821_stageA_uEightTerm q v u N k) 0 := by
  unfold entry821_stageA_uEightTerm
  fun_prop (disch := simpa [entry821_stageA_uEightDenominator] using hden)

/-- The Stage A 4φ3 term is continuous at u = 0 when its denominator is nonzero. -/
lemma entry821_stageA_uFourTerm_continuousAt
    (q v : ℂ) (hq : ‖q‖ < 1) (hv : v ≠ 0) (N k : ℕ)
    (hden : entry821_stageA_uFourDenominator q v 0 N k ≠ 0) :
    ContinuousAt (fun u : ℂ => entry821_stageA_uFourTerm q v u N k) 0 := by
  unfold entry821_stageA_uFourTerm
  fun_prop (disch := simpa [entry821_stageA_uFourDenominator] using hden)

/-- The Stage A 8φ7 sum is continuous at u = 0. -/
lemma entry821_stageA_uEightSum_continuousAt
    (q v : ℂ) (hq : ‖q‖ < 1) (hv : v ≠ 0) (N : ℕ)
    (hden : ∀ k ≤ N, entry821_stageA_uEightDenominator q v 0 N k ≠ 0) :
    ContinuousAt (fun u : ℂ => entry821_stageA_uEightSum q v u N) 0 := by
  unfold entry821_stageA_uEightSum
  refine tendsto_finset_sum (Finset.range (N + 1)) (fun k hk => ?_)
  have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact entry821_stageA_uEightTerm_continuousAt q v hq hv N k (hden k hkN)

/-- The Stage A 4φ3 sum is continuous at u = 0. -/
lemma entry821_stageA_uFourSum_continuousAt
    (q v : ℂ) (hq : ‖q‖ < 1) (hv : v ≠ 0) (N : ℕ)
    (hden : ∀ k ≤ N, entry821_stageA_uFourDenominator q v 0 N k ≠ 0) :
    ContinuousAt (fun u : ℂ => entry821_stageA_uFourSum q v u N) 0 := by
  unfold entry821_stageA_uFourSum
  refine tendsto_finset_sum (Finset.range (N + 1)) (fun k hk => ?_)
  have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact entry821_stageA_uFourTerm_continuousAt q v hq hv N k (hden k hkN)

/-- The Stage A prefactor is continuous at u = 0 when its denominator is nonzero. -/
lemma entry821_stageA_uPrefactor_continuousAt
    (q v : ℂ) (hq : ‖q‖ < 1) (N : ℕ)
    (hden : entry821_stageA_uPrefactorDenominator q v 0 N ≠ 0) :
    ContinuousAt (fun u : ℂ => entry821_stageA_uPrefactor q v u N) 0 := by
  unfold entry821_stageA_uPrefactor
  fun_prop (disch := simpa [entry821_stageA_uPrefactorDenominator] using hden)

/-- The Stage A prefactor at u = 0. -/
lemma entry821_stageA_uPrefactor_zero
    (q v : ℂ) (N : ℕ) :
    entry821_stageA_uPrefactor q v 0 N =
      RNotes.Upstream.finiteQPoch (omega * v * q) q N /
        RNotes.Upstream.finiteQPoch (omega * q) q N := by
  unfold entry821_stageA_uPrefactor
  simp [RNotes.Upstream.finiteQPoch]


/-! ### Bridge lemmas -/

/-- Stage A 8φ7 term equals standard Watson 8φ7 term for u ≠ 0. -/
lemma entry821_stageA_uEightTerm_eq_standard
    (q v u : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (N k : ℕ) :
    entry821_stageA_uEightTerm q v u N k =
      watsonStandardEightPhiTerm
        (omega * u) q (omega ^ 2 * u)
        (1 / u) u (1 / v) N k := by
  have hqdiv :
      q / omega = omega ^ 2 * q := by
    rw [div_eq_mul_inv, entry821_omega_inv]
    ring

  have hB :
      (omega * u) * q / (omega ^ 2 * u) =
        omega ^ 2 * q := by
    calc
      (omega * u) * q / (omega ^ 2 * u) =
          q / omega := by
            field_simp [omega_ne_zero, hu]
      _ = omega ^ 2 * q := hqdiv

  have hD :
      (omega * u) * q / u =
        omega * q := by
    field_simp [hu]

  have hHom :
      (omega * u) * q * u =
        omega * u ^ 2 * q := by
    ring

  have hE :
      (omega * u) * q / (1 / v) =
        omega * u * v * q := by
    field_simp [hv]

  have hArg :
      (omega * u) ^ 2 * q ^ (N + 2) /
          ((omega ^ 2 * u) * u * (1 / v)) =
        v * q ^ (N + 2) := by
    field_simp [omega_ne_zero, hu, hv]

  have hstage :
      entry821_stageA_uEightTerm q v u N k =
        watsonHomogeneousEightPhiTerm
          (omega * u) q (omega ^ 2 * u)
          u (1 / v) u N k := by
    unfold entry821_stageA_uEightTerm
      watsonHomogeneousEightPhiTerm
    rw [hB, hD, hHom, hE, hArg]
    ring

  have hhom :=
    watsonStandardEightPhiTerm_eq_homogeneous
      (omega * u) q (omega ^ 2 * u)
      u (1 / v) u N k
      (mul_ne_zero (pow_ne_zero 2 omega_ne_zero) hu)
      hu
      (one_div_ne_zero hv)
      hu

  have hswap :
      watsonStandardEightPhiTerm
          (omega * u) q (omega ^ 2 * u)
          (1 / u) u (1 / v) N k =
        watsonStandardEightPhiTerm
          (omega * u) q (omega ^ 2 * u)
          u (1 / u) (1 / v) N k := by
    unfold watsonStandardEightPhiTerm
    ring

  calc
    entry821_stageA_uEightTerm q v u N k =
        watsonHomogeneousEightPhiTerm
          (omega * u) q (omega ^ 2 * u)
          u (1 / v) u N k := hstage
    _ =
        watsonStandardEightPhiTerm
          (omega * u) q (omega ^ 2 * u)
          u (1 / u) (1 / v) N k := hhom.symm
    _ =
        watsonStandardEightPhiTerm
          (omega * u) q (omega ^ 2 * u)
          (1 / u) u (1 / v) N k := hswap.symm

/-- Stage A 4φ3 term equals standard Watson 4φ3 term for u ≠ 0. -/
lemma entry821_stageA_uFourTerm_eq_standard
    (q v u : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (N k : ℕ) :
    entry821_stageA_uFourTerm q v u N k =
      watsonStandardFourPhiTerm
        (omega * u) q (omega ^ 2 * u)
        (1 / u) u (1 / v) N k := by
  have hqdiv :
      q / omega = omega ^ 2 * q := by
    rw [div_eq_mul_inv, entry821_omega_inv]
    ring

  have hB :
      (omega * u) * q / (omega ^ 2 * u) =
        omega ^ 2 * q := by
    calc
      (omega * u) * q / (omega ^ 2 * u) =
          q / omega := by
            field_simp [omega_ne_zero, hu]
      _ = omega ^ 2 * q := hqdiv

  have hC :
      (omega * u) * q / (1 / u) =
        omega * u ^ 2 * q := by
    field_simp [hu]

  have hBC :
      (omega * u) * q /
          ((omega ^ 2 * u) * (1 / u)) =
        omega ^ 2 * u * q := by
    calc
      (omega * u) * q /
          ((omega ^ 2 * u) * (1 / u)) =
          (q / omega) * u := by
            field_simp [omega_ne_zero, hu]
      _ = omega ^ 2 * u * q := by
            rw [hqdiv]
            ring

  have hV :
      u * (1 / v) * q⁻¹ ^ N / (omega * u) =
        q⁻¹ ^ N / (omega * v) := by
    field_simp [omega_ne_zero, hu, hv]

  unfold entry821_stageA_uFourTerm
    watsonStandardFourPhiTerm
  rw [hB, hC, hBC, hV]

/-- Stage A prefactor equals standard Watson prefactor for u ≠ 0. -/
lemma entry821_stageA_uPrefactor_eq_standard
    (q v u : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (N : ℕ) :
    entry821_stageA_uPrefactor q v u N =
      watsonStandardPrefactor
        (omega * u) q u (1 / v) N := by
  have hDE :
      (omega * u) * q / (u * (1 / v)) =
        omega * v * q := by
    field_simp [hu, hv]

  have hD :
      (omega * u) * q / u =
        omega * q := by
    field_simp [hu]

  have hE :
      (omega * u) * q / (1 / v) =
        omega * u * v * q := by
    field_simp [hv]

  unfold entry821_stageA_uPrefactor
    watsonStandardPrefactor
  rw [hDE, hD, hE]


/-! ### Regularity with v fixed -/

/-- For every fixed terminating radius N, the Stage A Watson
specialization is regular eventually along any nonzero null sequence. -/
lemma entry821_stageA_u_watson_regularity_eventually
    (q v : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hv : v ≠ 0) (N : ℕ)
    (hUpperV :
      RNotes.Upstream.finiteQPoch (1 / v) q N ≠ 0)
    (hBalanceV :
      RNotes.Upstream.finiteQPoch
        (omega * v * q) q (N + 1) ≠ 0)
    (hTermV :
      RNotes.Upstream.finiteQPoch
        (q⁻¹ ^ N / (omega * v)) q N ≠ 0)
    {u : ℕ → ℂ}
    (hu : Tendsto u atTop (nhds 0))
    (hu0 : ∀ M, u M ≠ 0) :
    ∀ᶠ M in atTop,
      WatsonFiniteRegular
        (omega * u M) q (omega ^ 2 * u M)
        (1 / u M) (u M) (1 / v) N := by
  have hqN :
      RNotes.Upstream.finiteQPoch q q N ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq N

  have hBnorm : ‖q / omega‖ < 1 := by
    rw [norm_div, omega_norm_one, div_one]
    exact hq

  have hB :
      RNotes.Upstream.finiteQPoch
        (q / omega) q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one
      (q / omega) q hBnorm hq N

  have hDnorm : ‖omega * q‖ < 1 := by
    simpa [norm_mul, omega_norm_one] using hq

  have hD :
      RNotes.Upstream.finiteQPoch
        (omega * q) q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one
      (omega * q) q hDnorm hq N

  have hu2 :
      Tendsto (fun M => u M ^ 2) atTop (nhds 0) := by
    simpa using hu.pow 2

  have h1aEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu omega q 1

  have haqEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu (omega * q) q (2 * N + 1)

  have hbEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu (omega ^ 2) q N

  have hrecipEvent :=
    eventually_finiteQPoch_reciprocal_linear_ne_zero
      hu hu0 q 1 1
      hq0 one_ne_zero one_ne_zero N

  have hdEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu 1 q N

  have hLowerCEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu2 (omega * q) q N

  have hLowerEEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu (omega * v * q) q N

  have hBalanceBCEvent :=
    eventually_finiteQPoch_linear_ne_zero
      hu (q / omega) q (N + 1)

  filter_upwards
      [h1aEvent, haqEvent, hbEvent, hrecipEvent,
        hdEvent, hLowerCEvent, hLowerEEvent,
        hBalanceBCEvent] with
      M h1aM haqM hbM hrecipM hdM
        hLowerCM hLowerEM hBalanceBCM

  have h1a :
      1 - omega * u M ≠ 0 := by
    simpa [RNotes.Upstream.finiteQPoch] using h1aM

  have haq :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q) q (2 * N + 1) ≠ 0 := by
    rw [show
      ((omega * u M) * q) =
        (omega * q) * u M by ring]
    exact haqM

  have hrecip :
      RNotes.Upstream.finiteQPoch
        (1 / u M) q N ≠ 0 := by
    simpa using hrecipM

  have hd :
      RNotes.Upstream.finiteQPoch
        (u M) q N ≠ 0 := by
    simpa using hdM

  have hLowerB :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q /
          (omega ^ 2 * u M)) q N ≠ 0 := by
    have hparam :
        (omega * u M) * q /
            (omega ^ 2 * u M) =
          q / omega := by
      field_simp [omega_ne_zero, hu0 M] 
    rw [hparam]
    exact hB

  have hLowerC :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q /
          (1 / u M)) q N ≠ 0 := by
    have hparam :
        (omega * u M) * q /
            (1 / u M) =
          (omega * q) * (u M ^ 2) := by
      field_simp [hu0 M] 
    rw [hparam]
    exact hLowerCM

  have hLowerD :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q / u M) q N ≠ 0 := by
    have hparam :
        (omega * u M) * q / u M =
          omega * q := by
      field_simp [hu0 M]
    rw [hparam]
    exact hD

  have hLowerE :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q / (1 / v)) q N ≠ 0 := by
    have hparam :
        (omega * u M) * q / (1 / v) =
          (omega * v * q) * u M := by
      field_simp [hv] 
    rw [hparam]
    exact hLowerEM

  have hBalanceBC :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q /
          ((omega ^ 2 * u M) * (1 / u M)))
          q (N + 1) ≠ 0 := by
    have hparam :
        (omega * u M) * q /
            ((omega ^ 2 * u M) * (1 / u M)) =
          (q / omega) * u M := by
      field_simp [omega_ne_zero, hu0 M] 
    rw [hparam]
    exact hBalanceBCM

  have hBalanceDE :
      RNotes.Upstream.finiteQPoch
        ((omega * u M) * q /
          (u M * (1 / v)))
          q (N + 1) ≠ 0 := by
    have hparam :
        (omega * u M) * q /
            (u M * (1 / v)) =
          omega * v * q := by
      field_simp [hu0 M, hv] 
    rw [hparam]
    exact hBalanceV

  have hTerm :
      RNotes.Upstream.finiteQPoch
        (u M * (1 / v) * q⁻¹ ^ N /
          (omega * u M)) q N ≠ 0 := by
    have hparam :
        u M * (1 / v) * q⁻¹ ^ N /
            (omega * u M) =
          q⁻¹ ^ N / (omega * v) := by
      field_simp [omega_ne_zero, hu0 M, hv] 
    rw [hparam]
    exact hTermV

  refine
    { scalars := ⟨
        mul_ne_zero omega_ne_zero (hu0 M),
        hq0,
        mul_ne_zero
          (pow_ne_zero 2 omega_ne_zero) (hu0 M),
        one_div_ne_zero (hu0 M),
        hu0 M,
        one_div_ne_zero hv,
        h1a⟩
      qN := hqN
      aq2N1 := haq
      upperN := ⟨hbM, hrecip, hd, hUpperV⟩
      lowerN := ⟨hLowerB, hLowerC, hLowerD, hLowerE⟩
      balanceN1 := ⟨hBalanceBC, hBalanceDE⟩
      terminatingFourN := hTerm }

/-! ### Main Stage A theorem -/

/-- Stage A: u → 0 limit of the finite Watson identity (v fixed nonzero). -/
theorem entry821_stageA_u_limit
    (q v : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hv : v ≠ 0) (N : ℕ)
    (hUpperV :
      RNotes.Upstream.finiteQPoch (1 / v) q N ≠ 0)
    (hBalanceV :
      RNotes.Upstream.finiteQPoch
        (omega * v * q) q (N + 1) ≠ 0)
    (hTermV :
      RNotes.Upstream.finiteQPoch
        (q⁻¹ ^ N / (omega * v)) q N ≠ 0)
    (hden8 : ∀ k ≤ N,
      entry821_stageA_uEightDenominator
        q v 0 N k ≠ 0)
    (hden4 : ∀ k ≤ N,
      entry821_stageA_uFourDenominator
        q v 0 N k ≠ 0)
    (hdenPref :
      entry821_stageA_uPrefactorDenominator q v 0 N ≠ 0) :
    entry821_stageA_uEightSum q v 0 N =
      entry821_stageA_uPrefactor q v 0 N *
        entry821_stageA_uFourSum q v 0 N := by
  let u : ℕ → ℂ := fun M => q ^ (M + 1)

  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_add_atTop_nat 1)

  have hu0 : ∀ M, u M ≠ 0 :=
    fun M => pow_ne_zero _ hq0

  have hreg :=
    entry821_stageA_u_watson_regularity_eventually
      q v hq hq0 hv N
      hUpperV hBalanceV hTermV
      hu hu0

  have heq : ∀ᶠ M in atTop,
      entry821_stageA_uEightSum q v (u M) N =
        entry821_stageA_uPrefactor q v (u M) N *
          entry821_stageA_uFourSum q v (u M) N := by
    filter_upwards [hreg] with M hM

    have hwatson :=
      finiteWatsonStandardIdentity_of_regular
        (omega * u M) q (omega ^ 2 * u M)
        (1 / u M) (u M) (1 / v) N hM

    calc
      entry821_stageA_uEightSum q v (u M) N =
          ∑ k ∈ Finset.range (N + 1),
            watsonStandardEightPhiTerm
              (omega * u M) q (omega ^ 2 * u M)
              (1 / u M) (u M) (1 / v) N k := by
        unfold entry821_stageA_uEightSum
        apply Finset.sum_congr rfl
        intro k _hk
        exact
          entry821_stageA_uEightTerm_eq_standard
            q v (u M) (hu0 M) hv N k

      _ =
          watsonStandardPrefactor
              (omega * u M) q (u M) (1 / v) N *
            (∑ k ∈ Finset.range (N + 1),
              watsonStandardFourPhiTerm
                (omega * u M) q (omega ^ 2 * u M)
                (1 / u M) (u M) (1 / v) N k) :=
        hwatson

      _ =
          entry821_stageA_uPrefactor q v (u M) N *
            entry821_stageA_uFourSum q v (u M) N := by
        rw [← entry821_stageA_uPrefactor_eq_standard
          q v (u M) (hu0 M) hv N]
        congr 1
        unfold entry821_stageA_uFourSum
        apply Finset.sum_congr rfl
        intro k _hk
        exact
          (entry821_stageA_uFourTerm_eq_standard
            q v (u M) (hu0 M) hv N k).symm

  have hEightCont :
      ContinuousAt
        (fun z => entry821_stageA_uEightSum q v z N) 0 :=
    entry821_stageA_uEightSum_continuousAt
      q v hq hv N hden8

  have hFourCont :
      ContinuousAt
        (fun z => entry821_stageA_uFourSum q v z N) 0 :=
    entry821_stageA_uFourSum_continuousAt
      q v hq hv N hden4

  have hPrefCont :
      ContinuousAt
        (fun z => entry821_stageA_uPrefactor q v z N) 0 :=
    entry821_stageA_uPrefactor_continuousAt
      q v hq N hdenPref

  have hEight := hEightCont.tendsto.comp hu
  have hFour := hFourCont.tendsto.comp hu
  have hPref := hPrefCont.tendsto.comp hu

  exact tendsto_nhds_unique hEight
    ((hPref.mul hFour).congr'
      (heq.mono fun _ h => h.symm))

/-- Stage A endpoint identity with explicit prefactor. -/
theorem entry821_stageA_u_limit_explicit
    (q v : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hv : v ≠ 0) (N : ℕ)
    (hUpperV :
      RNotes.Upstream.finiteQPoch (1 / v) q N ≠ 0)
    (hBalanceV :
      RNotes.Upstream.finiteQPoch
        (omega * v * q) q (N + 1) ≠ 0)
    (hTermV :
      RNotes.Upstream.finiteQPoch
        (q⁻¹ ^ N / (omega * v)) q N ≠ 0)
    (hden8 : ∀ k ≤ N,
      entry821_stageA_uEightDenominator q v 0 N k ≠ 0)
    (hden4 : ∀ k ≤ N,
      entry821_stageA_uFourDenominator q v 0 N k ≠ 0)
    (hdenPref :
      entry821_stageA_uPrefactorDenominator q v 0 N ≠ 0) :
    entry821_stageA_uEightSum q v 0 N =
      (RNotes.Upstream.finiteQPoch (omega * v * q) q N /
        RNotes.Upstream.finiteQPoch (omega * q) q N) *
      entry821_stageA_uFourSum q v 0 N := by
  rw [← entry821_stageA_uPrefactor_zero q v N]
  exact entry821_stageA_u_limit
    q v hq hq0 hv N
    hUpperV hBalanceV hTermV hden8 hden4 hdenPref

/-! ### Stage B: Sequential v → 0 limit (u = 0 fixed) -/

/-- Stage B 8φ7 term: the Stage A 8φ7 term at u = 0, as a function of v. -/
noncomputable def entry821_stageB_vEightTerm
    (q v : ℂ) (N k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
      scaledInverseParameterDeformation q 1 v k *
      RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k) /
    (RNotes.Upstream.finiteQPoch q q k *
      RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
      RNotes.Upstream.finiteQPoch (omega * q) q k) *
    (q ^ (N + 2)) ^ k

/-- Stage B 4φ3 term: the Stage A 4φ3 term at u = 0, as a function of v. -/
noncomputable def entry821_stageB_vFourTerm
    (q v : ℂ) (N k : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k *
      scaledInverseParameterDeformation q 1 v k) /
    (RNotes.Upstream.finiteQPochhammer q k *
      RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
      scaledInverseParameterDeformation q (q⁻¹ ^ N / omega) v k) *
    q ^ k

/-- Stage B 8φ7 sum over k = 0..N. -/
noncomputable def entry821_stageB_vEightSum
    (q v : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), entry821_stageB_vEightTerm q v N k

/-- Stage B 4φ3 sum over k = 0..N. -/
noncomputable def entry821_stageB_vFourSum
    (q v : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), entry821_stageB_vFourTerm q v N k

/-- Stage B prefactor: the Stage A prefactor at u = 0, as a function of v. -/
noncomputable def entry821_stageB_vPrefactor
    (q v : ℂ) (N : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (omega * v * q) q N /
    RNotes.Upstream.finiteQPoch (omega * q) q N

/-- Denominator of the Stage B 8φ7 term. -/
noncomputable def entry821_stageB_vEightDenominator
    (q v : ℂ) (N k : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch q q k *
    RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
    RNotes.Upstream.finiteQPoch (omega * q) q k

/-- Denominator of the Stage B 4φ3 term. -/
noncomputable def entry821_stageB_vFourDenominator
    (q v : ℂ) (N k : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPochhammer q k *
    RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
    scaledInverseParameterDeformation q (q⁻¹ ^ N / omega) v k

/-- Denominator of the Stage B prefactor. -/
noncomputable def entry821_stageB_vPrefactorDenominator
    (q v : ℂ) (N : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (omega * q) q N

/-- The Stage B 8φ7 term is continuous at v = 0 when its denominator is nonzero. -/
lemma entry821_stageB_vEightTerm_continuousAt
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ)
    (hden : entry821_stageB_vEightDenominator q 0 N k ≠ 0) :
    ContinuousAt (fun v : ℂ => entry821_stageB_vEightTerm q v N k) 0 := by
  unfold entry821_stageB_vEightTerm
  fun_prop (disch := simpa [entry821_stageB_vEightDenominator] using hden)

/-- The Stage B 4φ3 term is continuous at v = 0 when its denominator is nonzero. -/
lemma entry821_stageB_vFourTerm_continuousAt
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ)
    (hden : entry821_stageB_vFourDenominator q 0 N k ≠ 0) :
    ContinuousAt (fun v : ℂ => entry821_stageB_vFourTerm q v N k) 0 := by
  unfold entry821_stageB_vFourTerm
  fun_prop (disch := simpa [entry821_stageB_vFourDenominator] using hden)

/-- The Stage B 8φ7 sum is continuous at v = 0. -/
lemma entry821_stageB_vEightSum_continuousAt
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ)
    (hden : ∀ k ≤ N, entry821_stageB_vEightDenominator q 0 N k ≠ 0) :
    ContinuousAt (fun v : ℂ => entry821_stageB_vEightSum q v N) 0 := by
  unfold entry821_stageB_vEightSum
  refine tendsto_finset_sum (Finset.range (N + 1)) (fun k hk => ?_)
  have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact entry821_stageB_vEightTerm_continuousAt q hq N k (hden k hkN)

/-- The Stage B 4φ3 sum is continuous at v = 0. -/
lemma entry821_stageB_vFourSum_continuousAt
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ)
    (hden : ∀ k ≤ N, entry821_stageB_vFourDenominator q 0 N k ≠ 0) :
    ContinuousAt (fun v : ℂ => entry821_stageB_vFourSum q v N) 0 := by
  unfold entry821_stageB_vFourSum
  refine tendsto_finset_sum (Finset.range (N + 1)) (fun k hk => ?_)
  have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact entry821_stageB_vFourTerm_continuousAt q hq N k (hden k hkN)

/-- The Stage B prefactor is continuous at v = 0 when its denominator is nonzero. -/
lemma entry821_stageB_vPrefactor_continuousAt
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ)
    (hden : entry821_stageB_vPrefactorDenominator q 0 N ≠ 0) :
    ContinuousAt (fun v : ℂ => entry821_stageB_vPrefactor q v N) 0 := by
  unfold entry821_stageB_vPrefactor
  fun_prop (disch := simpa [entry821_stageB_vPrefactorDenominator] using hden)

/-- The Stage B prefactor at v = 0. -/
lemma entry821_stageB_vPrefactor_zero
    (q : ℂ) (N : ℕ) :
    entry821_stageB_vPrefactor q 0 N = 1 / RNotes.Upstream.finiteQPoch (omega * q) q N := by
  unfold entry821_stageB_vPrefactor
  simp [RNotes.Upstream.finiteQPoch]

/-! ### Bridge lemmas for Stage B -/

/-- Stage B 8φ7 term equals Stage A 8φ7 term at u = 0 for v ≠ 0. -/
lemma entry821_stageB_vEightTerm_eq_stageA
    (q v : ℂ) (hv : v ≠ 0) (N k : ℕ) :
    entry821_stageB_vEightTerm q v N k =
      entry821_stageA_uEightTerm q v 0 N k := by
  unfold entry821_stageB_vEightTerm entry821_stageA_uEightTerm
  have hdeform : scaledInverseParameterDeformation q 1 0 k = (-1 : ℂ) ^ k * q ^ Nat.choose k 2 := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation_at_zero]
  have hzero1 : RNotes.Upstream.finiteQPoch (omega * 0) q k = 1 := by simp [RNotes.Upstream.finiteQPoch]
  have hzero2 : RNotes.Upstream.finiteQPoch (omega ^ 2 * 0) q k = 1 := by simp [RNotes.Upstream.finiteQPoch]
  have hzero3 : RNotes.Upstream.finiteQPoch 0 q k = 1 := by simp [RNotes.Upstream.finiteQPoch]
  have hzero4 : RNotes.Upstream.finiteQPoch (omega * 0 ^ 2 * q) q k = 1 := by simp [RNotes.Upstream.finiteQPoch]
  have hzero5 : RNotes.Upstream.finiteQPoch (omega * 0 * v * q) q k = 1 := by simp [RNotes.Upstream.finiteQPoch]
  have hzero6 : RNotes.Upstream.finiteQPoch (omega * 0 * q ^ (N + 1)) q k = 1 := by simp [RNotes.Upstream.finiteQPoch]
  have hnum : (1 - omega * 0 * q ^ (2 * k)) / (1 - omega * 0) = 1 := by simp
  have hdeform_v :
      RNotes.Upstream.finiteQPoch (1 / v) q k =
        scaledInverseParameterDeformation q 1 v k / v ^ k := by
    have := RNotes.PartII.Chapter03.Entry_3_4_2.finitePoch_div_mul_pow_eq_scaledDeformation q 1 v hv k
    field_simp [hv, one_div] at this ⊢
    <;> simp_all [RNotes.Upstream.finiteQPoch]
  have hvpow : (v * q ^ (N + 2)) ^ k = v ^ k * (q ^ (N + 2)) ^ k := by
    rw [mul_pow]
  rw [hdeform, hzero1, hzero2, hzero3, hzero4, hzero5, hzero6, hnum, hdeform_v, hvpow]
  field_simp [hv]

/-- Stage B 4φ3 term equals Stage A 4φ3 term at u = 0 for v ≠ 0. -/
lemma entry821_stageB_vFourTerm_eq_stageA
    (q v : ℂ) (hv : v ≠ 0) (N k : ℕ) :
    entry821_stageB_vFourTerm q v N k =
      entry821_stageA_uFourTerm q v 0 N k := by
  unfold entry821_stageB_vFourTerm entry821_stageA_uFourTerm
  have hzero1 : RNotes.Upstream.finiteQPoch 0 q k = 1 := by simp [RNotes.Upstream.finiteQPoch]
  have hzero2 : RNotes.Upstream.finiteQPoch (omega ^ 2 * 0 * q) q k = 1 := by simp [RNotes.Upstream.finiteQPoch]
  have hzero3 : RNotes.Upstream.finiteQPoch (omega * 0 ^ 2 * q) q k = 1 := by simp [RNotes.Upstream.finiteQPoch]
  rw [hzero1, hzero2, hzero3]
  have hdeform1 :
      RNotes.Upstream.finiteQPoch (1 / v) q k =
        scaledInverseParameterDeformation q 1 v k / v ^ k := by
    have := RNotes.PartII.Chapter03.Entry_3_4_2.finitePoch_div_mul_pow_eq_scaledDeformation q 1 v hv k
    field_simp [hv, one_div] at this ⊢
    <;> simp_all [RNotes.Upstream.finiteQPoch]
  have hdeform2 :
      RNotes.Upstream.finiteQPoch (q⁻¹ ^ N / (omega * v)) q k =
        scaledInverseParameterDeformation q (q⁻¹ ^ N / omega) v k / v ^ k := by
    have hparam : q⁻¹ ^ N / (omega * v) = (q⁻¹ ^ N / omega) / v := by
      field_simp [omega_ne_zero, hv]
    rw [hparam]
    have := RNotes.PartII.Chapter03.Entry_3_4_2.finitePoch_div_mul_pow_eq_scaledDeformation q (q⁻¹ ^ N / omega) v hv k
    field_simp [hv, one_div] at this ⊢
    <;> simp_all [RNotes.Upstream.finiteQPoch]
  rw [hdeform1, hdeform2]
  field_simp [hv]

/-- Stage B prefactor equals Stage A prefactor at u = 0 for all v. -/
lemma entry821_stageB_vPrefactor_eq_stageA
    (q v : ℂ) (N : ℕ) :
    entry821_stageB_vPrefactor q v N =
      entry821_stageA_uPrefactor q v 0 N := by
  unfold entry821_stageB_vPrefactor entry821_stageA_uPrefactor
  have hzero1 : RNotes.Upstream.finiteQPoch (omega * 0 * q) q N = 1 := by simp [RNotes.Upstream.finiteQPoch]
  have hzero2 : RNotes.Upstream.finiteQPoch (omega * 0 * v * q) q N = 1 := by simp [RNotes.Upstream.finiteQPoch]
  rw [hzero1, hzero2]
  simp

/-! ### Main Stage B theorem -/

/-- Stage B: v → 0 limit of the Stage A endpoint identity. -/
theorem entry821_stageB_v_limit
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ)
    (hden8 : ∀ k ≤ N, entry821_stageB_vEightDenominator q 0 N k ≠ 0)
    (hden4 : ∀ k ≤ N, entry821_stageB_vFourDenominator q 0 N k ≠ 0)
    (hdenPref : entry821_stageB_vPrefactorDenominator q 0 N ≠ 0)
    (hUpperV : ∀ᶠ M in atTop, RNotes.Upstream.finiteQPoch (1 / q ^ (M + 1)) q N ≠ 0)
    (hBalanceV : ∀ᶠ M in atTop, RNotes.Upstream.finiteQPoch (omega * q ^ (M + 1) * q) q (N + 1) ≠ 0)
    (hTermV : ∀ᶠ M in atTop, RNotes.Upstream.finiteQPoch (q⁻¹ ^ N / (omega * q ^ (M + 1))) q N ≠ 0)
    (hden8M : ∀ᶠ M in atTop, ∀ k ≤ N, entry821_stageA_uEightDenominator q (q ^ (M + 1)) 0 N k ≠ 0)
    (hden4M : ∀ᶠ M in atTop, ∀ k ≤ N, entry821_stageA_uFourDenominator q (q ^ (M + 1)) 0 N k ≠ 0)
    (hdenPrefM : ∀ᶠ M in atTop, entry821_stageA_uPrefactorDenominator q (q ^ (M + 1)) 0 N ≠ 0) :
    entry821_stageB_vEightSum q 0 N =
      entry821_stageB_vPrefactor q 0 N *
        entry821_stageB_vFourSum q 0 N := by
  let v : ℕ → ℂ := fun M => q ^ (M + 1)

  have hv : Tendsto v atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_add_atTop_nat 1)

  have hv0 : ∀ M, v M ≠ 0 :=
    fun M => pow_ne_zero _ hq0

  -- Bridge lemmas: Stage B terms equal Stage A terms at u = 0
  have hEightBridge : ∀ M,
      entry821_stageB_vEightSum q (v M) N =
        entry821_stageA_uEightSum q (v M) 0 N := by
    intro M
    unfold entry821_stageB_vEightSum entry821_stageA_uEightSum
    apply Finset.sum_congr rfl
    intro k hk
    exact entry821_stageB_vEightTerm_eq_stageA q (v M) (hv0 M) N k

  have hFourBridge : ∀ M,
      entry821_stageB_vFourSum q (v M) N =
        entry821_stageA_uFourSum q (v M) 0 N := by
    intro M
    unfold entry821_stageB_vFourSum entry821_stageA_uFourSum
    apply Finset.sum_congr rfl
    intro k hk
    exact entry821_stageB_vFourTerm_eq_stageA q (v M) (hv0 M) N k

  have hPrefBridge : ∀ M,
      entry821_stageB_vPrefactor q (v M) N =
        entry821_stageA_uPrefactor q (v M) 0 N := by
    intro M
    exact entry821_stageB_vPrefactor_eq_stageA q (v M) N

  -- Continuity at v = 0
  have hEightCont :
      ContinuousAt (fun v => entry821_stageB_vEightSum q v N) 0 :=
    entry821_stageB_vEightSum_continuousAt q hq N hden8

  have hFourCont :
      ContinuousAt (fun v => entry821_stageB_vFourSum q v N) 0 :=
    entry821_stageB_vFourSum_continuousAt q hq N hden4

  have hPrefCont :
      ContinuousAt (fun v => entry821_stageB_vPrefactor q v N) 0 :=
    entry821_stageB_vPrefactor_continuousAt q hq N hdenPref

  -- Tendsto along the path v M
  have hEight := hEightCont.tendsto.comp hv
  have hFour := hFourCont.tendsto.comp hv
  have hPref := hPrefCont.tendsto.comp hv

  -- The identity holds eventually along the path
  have hEq : ∀ᶠ M in atTop,
      entry821_stageB_vEightSum q (v M) N =
        entry821_stageB_vPrefactor q (v M) N *
          entry821_stageB_vFourSum q (v M) N := by
    filter_upwards [hUpperV, hBalanceV, hTermV, hden8M, hden4M, hdenPrefM] with M hUpperV_M hBalanceV_M hTermV_M hden8M_M hden4M_M hdenPrefM_M
    have hvM0 : v M ≠ 0 := hv0 M
    -- Apply Stage A endpoint identity for this M
    have hden8M_M' : ∀ k ≤ N, entry821_stageA_uEightDenominator q (v M) 0 N k ≠ 0 := by
      intro k hk
      exact hden8M_M k hk
    have hden4M_M' : ∀ k ≤ N, entry821_stageA_uFourDenominator q (v M) 0 N k ≠ 0 := by
      intro k hk
      exact hden4M_M k hk
    have hStageA_M := entry821_stageA_u_limit
      q (v M) hq hq0 hvM0 N
      hUpperV_M hBalanceV_M hTermV_M hden8M_M' hden4M_M' hdenPrefM_M
    calc
      entry821_stageB_vEightSum q (v M) N =
          entry821_stageA_uEightSum q (v M) 0 N := by
        exact hEightBridge M
      _ = entry821_stageA_uPrefactor q (v M) 0 N *
            entry821_stageA_uFourSum q (v M) 0 N := by
        exact hStageA_M
      _ = entry821_stageB_vPrefactor q (v M) N *
            entry821_stageA_uFourSum q (v M) 0 N := by
        rw [hPrefBridge M]
      _ = entry821_stageB_vPrefactor q (v M) N *
            entry821_stageB_vFourSum q (v M) N := by
        rw [hFourBridge M]

  -- Use uniqueness of limits
  have hEightAtZero :
      Tendsto (fun M => entry821_stageB_vEightSum q (v M) N) atTop
        (nhds (entry821_stageB_vEightSum q 0 N)) := by
    exact hEight

  have hRightAtZero :
      Tendsto (fun M => entry821_stageB_vPrefactor q (v M) N *
                         entry821_stageB_vFourSum q (v M) N) atTop
        (nhds (entry821_stageB_vPrefactor q 0 N *
                entry821_stageB_vFourSum q 0 N)) := by
    exact hPref.mul hFour

  -- Conclude by uniqueness of limits
  exact tendsto_nhds_unique hEightAtZero
    (hRightAtZero.congr' (hEq.mono fun _ h => h.symm))

/-! ### Discharging Stage B hypotheses -/

open RNotesQseries

/-- Over a field, a finite q-Pochhammer vanishes exactly when one of its factors does. -/
theorem qPoch_eq_zero_iff {R : Type*} [Field R] (a q : R) (n : ℕ) :
    qPoch a q n = 0 ↔ ∃ j < n, 1 - a * q ^ j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [qPoch_succ, mul_eq_zero, ih]
      constructor
      · rintro (⟨j, hj, hjj⟩ | h)
        · exact ⟨j, by omega, hjj⟩
        · exact ⟨n, by omega, h⟩
      · rintro ⟨j, hj, hjj⟩
        rcases (Nat.lt_succ_iff_lt_or_eq.mp hj) with h | h
        · exact Or.inl ⟨j, h, hjj⟩
        · subst h; exact Or.inr hjj

/-- Contrapositive form: nonvanishing is "no factor vanishes". -/
theorem qPoch_ne_zero_iff {R : Type*} [Field R] (a q : R) (n : ℕ) :
    qPoch a q n ≠ 0 ↔ ∀ j < n, 1 - a * q ^ j ≠ 0 := by
  rw [Ne, qPoch_eq_zero_iff]
  push_neg
  rfl

/-- Balance of powers for a nonzero real. -/
theorem norm_pow_balance (r : ℝ) (hr : r ≠ 0) (N j M : ℕ) :
    (1 / r) ^ N * r ^ j = r ^ (M + 1) * r ^ ((j : ℤ) - N - M - 1) := by
  rw [one_div, inv_pow, ← zpow_natCast r N, ← zpow_neg, ← zpow_natCast r j,
      ← zpow_natCast r (M + 1), ← zpow_add₀ hr, ← zpow_add₀ hr]
  congr 1
  push_cast
  ring

/-- hTermV holds for ALL M: the terminating factor is always nonzero. -/
lemma entry821_stageB_hTermV_all
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) (M : ℕ) :
    RNotes.Upstream.finiteQPoch (q⁻¹ ^ N / (omega * q ^ (M + 1))) q N ≠ 0 := by
  intro h_zero
  rw [RNotes.Upstream.finiteQPoch] at h_zero
  have h_factor := (qPoch_eq_zero_iff (q⁻¹ ^ N / (omega * q ^ (M + 1))) q N).mp h_zero
  obtain ⟨j, hj, h_factor_j⟩ := h_factor
  -- Factor j vanishes: 1 - a*q^j = 0 where a = q^(-N)/(omega*q^(M+1))
  have h_a : q⁻¹ ^ N / (omega * q ^ (M + 1)) * q ^ j = 1 := by
    field_simp [omega_ne_zero, hq0, pow_ne_zero _ hq0] at h_factor_j ⊢
    <;> simp_all [sub_eq_zero]
  -- Rearrange: q^j = omega * q^(N+M+1)
  have h_qpow : q ^ j = omega * q ^ (N + M + 1) := by
    have h1 : q⁻¹ ^ N * q ^ j = omega * q ^ (M + 1) := by
      calc
        q⁻¹ ^ N * q ^ j = (omega * q ^ (M + 1)) * (q⁻¹ ^ N / (omega * q ^ (M + 1)) * q ^ j) := by
          field_simp [omega_ne_zero, hq0, pow_ne_zero _ hq0]
          <;> ring_nf
        _ = (omega * q ^ (M + 1)) * 1 := by rw [h_a]
        _ = omega * q ^ (M + 1) := by ring
    calc
      q ^ j = q ^ N * q⁻¹ ^ N * q ^ j := by
        have : q ^ N * q⁻¹ ^ N = 1 := by
          simp [zpow_ofNat]
          field_simp [hq0]
          <;> ring_nf
        rw [this]
        ring
      _ = q ^ N * (q⁻¹ ^ N * q ^ j) := by ring
      _ = q ^ N * (omega * q ^ (M + 1)) := by rw [h1]
      _ = omega * q ^ (N + M + 1) := by ring
  -- Take norms: |q|^j = |q|^(N+M+1) since |omega| = 1
  have h_norm_eq : ‖q‖ ^ j = ‖q‖ ^ (N + M + 1) := by
    calc
      ‖q‖ ^ j = ‖q ^ j‖ := by simp [norm_pow]
      _ = ‖omega * q ^ (N + M + 1)‖ := by rw [h_qpow]
      _ = ‖omega‖ * ‖q ^ (N + M + 1)‖ := by simp [norm_mul]
      _ = 1 * ‖q ^ (N + M + 1)‖ := by rw [omega_norm_one]
      _ = ‖q ^ (N + M + 1)‖ := by ring
      _ = ‖q‖ ^ (N + M + 1) := by simp [norm_pow]
  -- Since 0 < |q| < 1, the map k ↦ |q|^k is strictly decreasing, hence injective
  have h_j_eq : j = N + M + 1 := by
    have h0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have h1 : ‖q‖ < 1 := hq
    have h_inj : Function.Injective (fun k : ℕ => ‖q‖ ^ k) :=
      pow_right_strictAnti₀ h0 h1 |>.injective
    apply h_inj
    exact h_norm_eq
  -- But j < N, contradiction since N <= N+M+1
  have h_contra : j < N := hj
  have h_N_le : N ≤ N + M + 1 := by omega
  linarith

/-- hTermV holds eventually (in fact, always). -/
lemma entry821_stageB_hTermV
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    ∀ᶠ M in atTop, RNotes.Upstream.finiteQPoch (q⁻¹ ^ N / (omega * q ^ (M + 1))) q N ≠ 0 := by
  apply Filter.Eventually.of_forall
  intro M
  exact entry821_stageB_hTermV_all q hq hq0 N M

/-- hUpperV holds for M >= N: the upper parameter is nonzero eventually. -/
lemma entry821_stageB_hUpperV
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    ∀ᶠ M in atTop, RNotes.Upstream.finiteQPoch (1 / q ^ (M + 1)) q N ≠ 0 := by
  rw [Filter.eventually_atTop]
  use N
  intro M hM
  intro h_zero
  rw [RNotes.Upstream.finiteQPoch] at h_zero
  have h_factor := (qPoch_eq_zero_iff (1 / q ^ (M + 1)) q N).mp h_zero
  obtain ⟨j, hj, h_factor_j⟩ := h_factor
  -- Factor j vanishes: 1 - q^(-M-1)*q^j = 0, so q^j = q^(M+1)
  have h_qpow : q ^ j = q ^ (M + 1) := by
    field_simp [hq0, pow_ne_zero _ hq0] at h_factor_j ⊢
    <;> simp_all [sub_eq_zero]
  -- Since |q| < 1, q^j = q^(M+1) implies j = M+1
  have h_norm_eq : ‖q‖ ^ j = ‖q‖ ^ (M + 1) := by
    calc
      ‖q‖ ^ j = ‖q ^ j‖ := by simp [norm_pow]
      _ = ‖q ^ (M + 1)‖ := by rw [h_qpow]
      _ = ‖q‖ ^ (M + 1) := by simp [norm_pow]
  have h_j_eq : j = M + 1 := by
    by_contra h_ne
    cases' lt_or_gt_of_ne h_ne with h_j_lt h_j_gt
    · -- j < M+1: |q|^j > |q|^(M+1)
      have : ‖q‖ ^ (M + 1) < ‖q‖ ^ j := by
        apply pow_lt_pow_right_of_lt_one₀ (by positivity) hq h_j_lt
      linarith
    · -- j > M+1: |q|^j < |q|^(M+1)
      have : ‖q‖ ^ j < ‖q‖ ^ (M + 1) := by
        apply pow_lt_pow_right_of_lt_one₀ (by positivity) hq h_j_gt
      linarith
  -- But j < N <= M, so j < M+1, contradiction
  have h_j_lt : j < N := hj
  have h_N_le : N ≤ M := by omega
  linarith

/-- hBalanceV holds eventually: the balance parameter is nonzero for large M. -/
lemma entry821_stageB_hBalanceV_forall
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N M : ℕ)
    (hM : N + 1 ≤ M) :
    RNotes.Upstream.finiteQPoch (omega * q ^ (M + 1) * q) q (N + 1) ≠ 0 := by
  rw [RNotes.Upstream.finiteQPoch]
  -- Use qPoch_ne_zero_iff: show all factors are nonzero
  rw [qPoch_ne_zero_iff]
  intro k hk
  -- Factor k: 1 - omega * q^(M+2) * q^k = 1 - omega * q^(M+2+k)
  -- This vanishes iff omega * q^(M+2+k) = 1
  -- But |omega * q^(M+2+k)| = |q|^(M+2+k) < 1, so it can't equal 1
  intro h_factor
  have h_eq : omega * q ^ (M + 2 + k) = 1 := by
    simp [sub_eq_zero] at h_factor
    have h1 : omega * q ^ (M + 1) * q * q ^ k = 1 := by
      rw [eq_comm] at h_factor
      simpa [mul_assoc] using h_factor
    have h2 : q ^ (1 + k) = q * q ^ k := by
      rw [pow_add]
      simp [pow_one]
    calc
      omega * q ^ (M + 2 + k) = omega * q ^ (M + 1 + 1 + k) := by ring_nf
      _ = omega * q ^ (M + 1 + (1 + k)) := by ring_nf
      _ = omega * (q ^ (M + 1) * q ^ (1 + k)) := by
        simp [pow_add]
      _ = omega * (q ^ (M + 1) * q * q ^ k) := by
        rw [h2]
        ring_nf
      _ = 1 := by
        rw [← mul_assoc, ← mul_assoc]
        exact h1
  have h_norm : ‖omega * q ^ (M + 2 + k)‖ < 1 := by
    calc
      ‖omega * q ^ (M + 2 + k)‖ = ‖omega‖ * ‖q ^ (M + 2 + k)‖ := by simp
      _ = 1 * ‖q ^ (M + 2 + k)‖ := by rw [omega_norm_one]
      _ = ‖q‖ ^ (M + 2 + k) := by simp [norm_pow]
      _ < 1 := by
        apply pow_lt_one₀ (by positivity) hq
        omega
  have h_contra : ‖omega * q ^ (M + 2 + k)‖ = 1 := by
    rw [h_eq]
    simp
  linarith

/-- hBalanceV holds eventually. -/
lemma entry821_stageB_hBalanceV
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    ∀ᶠ M in atTop, RNotes.Upstream.finiteQPoch (omega * q ^ (M + 1) * q) q (N + 1) ≠ 0 := by
  rw [Filter.eventually_atTop]
  use N + 1
  intro M hM
  exact entry821_stageB_hBalanceV_forall q hq hq0 N M hM

/-! ### Denominator hypotheses -/

/-- The Stage A 8φ7 denominator at u = 0, v = q^(M+1) is always nonzero. -/
lemma entry821_stageB_hden8_all
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N k : ℕ) (M : ℕ) :
    entry821_stageA_uEightDenominator q (q ^ (M + 1)) 0 N k ≠ 0 := by
  unfold entry821_stageA_uEightDenominator
  have hqN : RNotes.Upstream.finiteQPoch q q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq k
  have hBnorm : ‖omega ^ 2 * q‖ < 1 := by
    calc
      ‖omega ^ 2 * q‖ = ‖omega‖ ^ 2 * ‖q‖ := by simp [norm_mul, norm_pow]
      _ = 1 ^ 2 * ‖q‖ := by rw [omega_norm_one]
      _ = 1 * ‖q‖ := by norm_num
      _ = ‖q‖ := by ring
      _ < 1 := hq
  have hB : RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (omega ^ 2 * q) q hBnorm hq k
  have hDnorm : ‖omega * q‖ < 1 := by
    simpa [norm_mul, omega_norm_one] using hq
  have hD : RNotes.Upstream.finiteQPoch (omega * q) q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (omega * q) q hDnorm hq k
  have h0 : RNotes.Upstream.finiteQPoch 0 q k = 1 := by
    simp [RNotes.Upstream.finiteQPoch]
  calc
    RNotes.Upstream.finiteQPoch q q k *
      RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
      RNotes.Upstream.finiteQPoch (omega * 0 ^ 2 * q) q k *
      RNotes.Upstream.finiteQPoch (omega * q) q k *
      RNotes.Upstream.finiteQPoch (omega * 0 * q ^ (M + 1) * q) q k *
      RNotes.Upstream.finiteQPoch (omega * 0 * q ^ (N + 1)) q k
      = RNotes.Upstream.finiteQPoch q q k *
        RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
        RNotes.Upstream.finiteQPoch 0 q k *
        RNotes.Upstream.finiteQPoch (omega * q) q k *
        RNotes.Upstream.finiteQPoch 0 q k *
        RNotes.Upstream.finiteQPoch 0 q k := by
      simp [pow_zero, mul_zero, zero_mul]
    _ = RNotes.Upstream.finiteQPoch q q k *
        RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
        1 *
        RNotes.Upstream.finiteQPoch (omega * q) q k *
        1 *
        1 := by rw [h0]
    _ = RNotes.Upstream.finiteQPoch q q k *
        RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
        RNotes.Upstream.finiteQPoch (omega * q) q k := by ring
    _ ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero hqN hB
      · exact hD

lemma entry821_stageB_hden8M
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    ∀ᶠ M in atTop, ∀ k ≤ N, entry821_stageA_uEightDenominator q (q ^ (M + 1)) 0 N k ≠ 0 := by
  apply Filter.Eventually.of_forall
  intro M k hk
  exact entry821_stageB_hden8_all q hq hq0 N k M

/-- The Stage A 4φ3 denominator at u = 0, v = q^(M+1) is always nonzero. -/
lemma entry821_stageB_hden4_all
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N k : ℕ) (M : ℕ) (hk : k ≤ N) :
    entry821_stageA_uFourDenominator q (q ^ (M + 1)) 0 N k ≠ 0 := by
  unfold entry821_stageA_uFourDenominator
  have hqN : RNotes.Upstream.finiteQPochhammer q k ≠ 0 := by
    simp [RNotes.Upstream.finiteQPochhammer]
    rw [← RNotesQseries.qPoch_q_eq_qPochhammer q k]
    exact finiteEulerPochhammer_ne_zero q hq k
  have hBnorm : ‖omega ^ 2 * q‖ < 1 := by
    calc
      ‖omega ^ 2 * q‖ = ‖omega‖ ^ 2 * ‖q‖ := by simp [norm_mul, norm_pow]
      _ = 1 ^ 2 * ‖q‖ := by rw [omega_norm_one]
      _ = 1 * ‖q‖ := by norm_num
      _ = ‖q‖ := by ring
      _ < 1 := hq
  have hB : RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (omega ^ 2 * q) q hBnorm hq k
  have hTerm : RNotes.Upstream.finiteQPoch (q⁻¹ ^ N / (omega * q ^ (M + 1))) q k ≠ 0 := by
    let a := q⁻¹ ^ N / (omega * q ^ (M + 1))
    have hTermN : RNotes.Upstream.finiteQPoch a q N ≠ 0 :=
      entry821_stageB_hTermV_all q hq hq0 N M
    exact finiteQPoch_prefix_ne_zero_of_le a q hk hTermN
  have h0 : RNotes.Upstream.finiteQPoch 0 q k = 1 := by
    simp [RNotes.Upstream.finiteQPoch]
  calc
    RNotes.Upstream.finiteQPochhammer q k *
      RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
      RNotes.Upstream.finiteQPoch (omega * 0 ^ 2 * q) q k *
      RNotes.Upstream.finiteQPoch (q⁻¹ ^ N / (omega * q ^ (M + 1))) q k
      = RNotes.Upstream.finiteQPochhammer q k *
        RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
        RNotes.Upstream.finiteQPoch 0 q k *
        RNotes.Upstream.finiteQPoch (q⁻¹ ^ N / (omega * q ^ (M + 1))) q k := by
      simp [mul_zero, zero_mul]
    _ = RNotes.Upstream.finiteQPochhammer q k *
        RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
        1 *
        RNotes.Upstream.finiteQPoch (q⁻¹ ^ N / (omega * q ^ (M + 1))) q k := by rw [h0]
    _ = RNotes.Upstream.finiteQPochhammer q k *
        RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k *
        RNotes.Upstream.finiteQPoch (q⁻¹ ^ N / (omega * q ^ (M + 1))) q k := by ring
    _ ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero hqN hB
      · exact hTerm

lemma entry821_stageB_hden4M
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    ∀ᶠ M in atTop, ∀ k ≤ N, entry821_stageA_uFourDenominator q (q ^ (M + 1)) 0 N k ≠ 0 := by
  apply Filter.Eventually.of_forall
  intro M k hk
  exact entry821_stageB_hden4_all q hq hq0 N k M hk

/-- The Stage A prefactor denominator at u = 0, v = q^(M+1) is always nonzero. -/
lemma entry821_stageB_hdenPref_all
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) (M : ℕ) :
    entry821_stageA_uPrefactorDenominator q (q ^ (M + 1)) 0 N ≠ 0 := by
  unfold entry821_stageA_uPrefactorDenominator
  have hDnorm : ‖omega * q‖ < 1 := by
    simpa [norm_mul, omega_norm_one] using hq
  have hD : RNotes.Upstream.finiteQPoch (omega * q) q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (omega * q) q hDnorm hq N
  have h0 : RNotes.Upstream.finiteQPoch 0 q N = 1 := by
    simp [RNotes.Upstream.finiteQPoch]
  calc
    RNotes.Upstream.finiteQPoch (omega * q) q N *
      RNotes.Upstream.finiteQPoch (omega * 0 * q ^ (M + 1) * q) q N
      = RNotes.Upstream.finiteQPoch (omega * q) q N *
        RNotes.Upstream.finiteQPoch 0 q N := by
      simp [pow_zero, mul_zero, zero_mul]
    _ = RNotes.Upstream.finiteQPoch (omega * q) q N * 1 := by rw [h0]
    _ = RNotes.Upstream.finiteQPoch (omega * q) q N := by ring
    _ ≠ 0 := hD

lemma entry821_stageB_hdenPrefM
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    ∀ᶠ M in atTop, entry821_stageA_uPrefactorDenominator q (q ^ (M + 1)) 0 N ≠ 0 := by
  apply Filter.Eventually.of_forall
  intro M
  exact entry821_stageB_hdenPref_all q hq hq0 N M

/-! ### Unconditional Stage B theorem -/

/-- Stage B v → 0 limit with all hypotheses discharged. -/
theorem entry821_stageB_v_limit_unconditional
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ)
    (hden8 : ∀ k ≤ N, entry821_stageB_vEightDenominator q 0 N k ≠ 0)
    (hden4 : ∀ k ≤ N, entry821_stageB_vFourDenominator q 0 N k ≠ 0)
    (hdenPref : entry821_stageB_vPrefactorDenominator q 0 N ≠ 0) :
    entry821_stageB_vEightSum q 0 N =
      entry821_stageB_vPrefactor q 0 N *
        entry821_stageB_vFourSum q 0 N := by
  apply entry821_stageB_v_limit q hq hq0 N hden8 hden4 hdenPref
    (entry821_stageB_hUpperV q hq hq0 N)
    (entry821_stageB_hBalanceV q hq hq0 N)
    (entry821_stageB_hTermV q hq hq0 N)
    (entry821_stageB_hden8M q hq hq0 N)
    (entry821_stageB_hden4M q hq hq0 N)
    (entry821_stageB_hdenPrefM q hq hq0 N)

/-! ### Glue: Stage B at v=0 to cutoff sums -/

/-- The Stage B 8φ7 denominator at v = 0 is nonzero. -/
private lemma entry821_stageB_hden8_zero
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    ∀ k ≤ N, entry821_stageB_vEightDenominator q 0 N k ≠ 0 := by
  intro k hk
  unfold entry821_stageB_vEightDenominator
  have hqN : RNotes.Upstream.finiteQPoch q q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq k
  have hBnorm : ‖omega ^ 2 * q‖ < 1 := by
    calc
      ‖omega ^ 2 * q‖ = ‖omega‖ ^ 2 * ‖q‖ := by simp [norm_mul, norm_pow]
      _ = 1 ^ 2 * ‖q‖ := by rw [omega_norm_one]
      _ = 1 * ‖q‖ := by norm_num
      _ = ‖q‖ := by ring
      _ < 1 := hq
  have hB : RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (omega ^ 2 * q) q hBnorm hq k
  have hDnorm : ‖omega * q‖ < 1 := by
    simpa [norm_mul, omega_norm_one] using hq
  have hD : RNotes.Upstream.finiteQPoch (omega * q) q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (omega * q) q hDnorm hq k
  apply mul_ne_zero
  · apply mul_ne_zero hqN hB
  · exact hD

/-- The Stage B 4φ3 denominator at v = 0 is nonzero. -/
private lemma entry821_stageB_hden4_zero
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    ∀ k ≤ N, entry821_stageB_vFourDenominator q 0 N k ≠ 0 := by
  intro k hk
  unfold entry821_stageB_vFourDenominator
  have hqN : RNotes.Upstream.finiteQPochhammer q k ≠ 0 := by
    simp [RNotes.Upstream.finiteQPochhammer]
    rw [← RNotesQseries.qPoch_q_eq_qPochhammer q k]
    exact finiteEulerPochhammer_ne_zero q hq k
  have hBnorm : ‖omega ^ 2 * q‖ < 1 := by
    calc
      ‖omega ^ 2 * q‖ = ‖omega‖ ^ 2 * ‖q‖ := by simp [norm_mul, norm_pow]
      _ = 1 ^ 2 * ‖q‖ := by rw [omega_norm_one]
      _ = 1 * ‖q‖ := by norm_num
      _ = ‖q‖ := by ring
      _ < 1 := hq
  have hB : RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (omega ^ 2 * q) q hBnorm hq k
  have hdeform : scaledInverseParameterDeformation q (q⁻¹ ^ N / omega) 0 k =
        (-(q⁻¹ ^ N / omega)) ^ k * q ^ Nat.choose k 2 := by
    rw [RNotes.PartII.Chapter03.Entry_3_4_2.scaledInverseParameterDeformation_at_zero]
  have hdeform_ne : scaledInverseParameterDeformation q (q⁻¹ ^ N / omega) 0 k ≠ 0 := by
    rw [hdeform]
    apply mul_ne_zero
    · apply pow_ne_zero
      apply neg_ne_zero.mpr
      apply div_ne_zero
      · exact pow_ne_zero N (inv_ne_zero hq0)
      · exact omega_ne_zero
    · exact pow_ne_zero (Nat.choose k 2) hq0
  apply mul_ne_zero
  · apply mul_ne_zero hqN hB
  · exact hdeform_ne

/-- The Stage B prefactor denominator at v = 0 is nonzero. -/
private lemma entry821_stageB_hdenPref_zero
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    entry821_stageB_vPrefactorDenominator q 0 N ≠ 0 := by
  unfold entry821_stageB_vPrefactorDenominator
  have hDnorm : ‖omega * q‖ < 1 := by
    simpa [norm_mul, omega_norm_one] using hq
  exact finiteQPoch_ne_zero_of_norm_lt_one (omega * q) q hDnorm hq N

/-- The Stage B 8φ7 term at v = 0 equals the homogeneous term at t = 0. -/
private lemma entry821_stageB_vEightTerm_zero_eq_homogeneous
    (q : ℂ) (hq0 : q ≠ 0) (N k : ℕ) :
    entry821_stageB_vEightTerm q 0 N k =
      entry821_homogeneousEightPhiTerm q 0 N k := by
  unfold entry821_stageB_vEightTerm entry821_homogeneousEightPhiTerm

  have hdeform :
      scaledInverseParameterDeformation q 1 0 k =
        (-1 : ℂ) ^ k * q ^ Nat.choose k 2 := by
    rw [scaledInverseParameterDeformation_at_zero]

  have hzero1 : RNotes.Upstream.finiteQPoch (0 : ℂ) q k = 1 := by
    simp [RNotes.Upstream.finiteQPoch]

  have hzero2 : RNotes.Upstream.finiteQPoch (omega * 0) q k = 1 := by
    simp [RNotes.Upstream.finiteQPoch]

  have hzero3 : RNotes.Upstream.finiteQPoch (omega ^ 2 * 0) q k = 1 := by
    simp [RNotes.Upstream.finiteQPoch]

  have hzero4 : RNotes.Upstream.finiteQPoch (omega * 0 ^ 2 * q) q k = 1 := by
    simp [RNotes.Upstream.finiteQPoch]

  have hzero5 : RNotes.Upstream.finiteQPoch (omega * 0 * q ^ (N + 1)) q k = 1 := by
    simp [RNotes.Upstream.finiteQPoch]

  have hnum : (1 - omega * 0 * q ^ (2 * k)) / (1 - omega * 0) = 1 := by
    simp

  have hpow : (q ^ (N + 2)) ^ k = q ^ ((N + 2) * k) := by
    rw [pow_mul]

  rw [hdeform]
  rw [hzero1, hzero2, hzero3, hzero4, hzero5, hnum, hpow]
  ring_nf

/-- The Stage B 8φ7 term at v = 0 equals the endpoint term. -/
private lemma entry821_stageB_vEightTerm_zero_eq_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (N k : ℕ) :
    entry821_stageB_vEightTerm q 0 N k =
      entry821_eightEndpointTerm q N k := by
  rw [entry821_stageB_vEightTerm_zero_eq_homogeneous q hq0 N k]
  exact entry821_homogeneousEightPhiTerm_zero_eq q hq0 N k

/-- The Stage B 4φ3 term at v = 0 equals the endpoint term. -/
private lemma entry821_stageB_vFourTerm_zero_eq_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (N k : ℕ) :
    entry821_stageB_vFourTerm q 0 N k =
      entry821_fourEndpointTerm q N k := by
  -- Normalize the endpoint's zpow parameter to the Nat-power form
  -- used by Stage B.
  have hqinv :
      q ^ (-N : ℤ) = q⁻¹ ^ N := by
    rw [show (-N : ℤ) = -(N : ℤ) by omega,
      zpow_neg, zpow_natCast, inv_pow]

  -- Normalize finiteQPochhammer q k to finiteQPoch q q k.
  have hhammerEq :
      RNotes.Upstream.finiteQPoch q q k =
        RNotes.Upstream.finiteQPochhammer q k := by
    simpa only using
      RNotesQseries.qPoch_q_eq_qPochhammer q k

  -- The denominator deformation at v = 0 is nonzero.
  have hC :
      q⁻¹ ^ N / omega ≠ 0 := by
    exact div_ne_zero
      (pow_ne_zero N (inv_ne_zero hq0))
      omega_ne_zero

  have hscaledDen :
      scaledInverseParameterDeformation
          q (q⁻¹ ^ N / omega) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero
      (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hq0)

  -- This existing lemma contains all the (-1)^k, choose(k,2),
  -- q^(-Nk), and omega^(-k) bookkeeping:
  --
  --   deformation(1) / deformation(q^(-N)/omega)
  --     = omega^k * q^(N*k).
  have hratio :
      scaledInverseParameterDeformation q 1 0 k /
          scaledInverseParameterDeformation
            q (q⁻¹ ^ N / omega) 0 k =
        omega ^ k * q ^ (N * k) := by
    simpa only [hqinv] using
      entry821_scaledDeformationRatio_limit q hq0 N k

  -- Put the ratio identity in a form which rewrites the numerator
  -- of entry821_stageB_vFourTerm directly.
  have hclear :
      scaledInverseParameterDeformation q 1 0 k =
        (omega ^ k * q ^ (N * k)) *
          scaledInverseParameterDeformation
            q (q⁻¹ ^ N / omega) 0 k := by
    exact (div_eq_iff hscaledDen).mp hratio

  unfold entry821_stageB_vFourTerm
    entry821_fourEndpointTerm
    entry821_terminatingCoeff

  -- Both sides now use finiteQPoch (q⁻¹^N) q k.
  simp only [hqinv]

  -- Put the passive (q;q)_k denominator in the same representation.
  rw [← hhammerEq]

  -- Insert the scaled-deformation ratio.
  rw [hclear]

  -- Reassociate so mul_div_mul_right can cancel the deformation factor.
  have hreassoc :
      RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k *
          ((omega ^ k * q ^ (N * k)) *
            scaledInverseParameterDeformation
              q (q⁻¹ ^ N / omega) 0 k) =
        (RNotes.Upstream.finiteQPoch (q⁻¹ ^ N) q k *
            (omega ^ k * q ^ (N * k))) *
          scaledInverseParameterDeformation
            q (q⁻¹ ^ N / omega) 0 k := by
    ring

  rw [hreassoc]
  rw [mul_div_mul_right _ _ hscaledDen]

  -- What remains is only reassociation/commutativity:
  -- F * omega^k * q^(Nk) * q^k / D
  --   = (F * q^(Nk)) * omega^k * q^k / D.
  ring

/-- The Stage B 8φ7 sum at v = 0 equals the finite 8φ7 sum (endpoint terms). -/
private theorem entry821_stageB_vEightSum_zero_eq_finiteSum
    (q : ℂ) (hq0 : q ≠ 0) (N : ℕ) :
    entry821_stageB_vEightSum q 0 N =
      ∑ k ∈ Finset.range (N + 1), entry821_eightEndpointTerm q N k := by
  unfold entry821_stageB_vEightSum
  apply Finset.sum_congr rfl
  intro k hk
  exact entry821_stageB_vEightTerm_zero_eq_endpoint q hq0 N k

/-- The Stage B 4φ3 sum at v = 0 equals the finite 4φ3 sum (endpoint terms). -/
private theorem entry821_stageB_vFourSum_zero_eq_finiteSum
    (q : ℂ) (hq0 : q ≠ 0) (N : ℕ) :
    entry821_stageB_vFourSum q 0 N =
      ∑ k ∈ Finset.range (N + 1), entry821_fourEndpointTerm q N k := by
  unfold entry821_stageB_vFourSum
  apply Finset.sum_congr rfl
  intro k hk
  exact entry821_stageB_vFourTerm_zero_eq_endpoint q hq0 N k

/-- The Stage B 8φ7 sum at v = 0 equals the cutoff sum. -/
private theorem entry821_stageB_vEightSum_zero_eq_cutoff_sum
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    entry821_stageB_vEightSum q 0 N =
      ∑ k ∈ Finset.range (N + 1), entry821_eightCutoffTerm q N k := by
  calc
    entry821_stageB_vEightSum q 0 N =
      ∑ k ∈ Finset.range (N + 1), entry821_eightEndpointTerm q N k := by
      exact entry821_stageB_vEightSum_zero_eq_finiteSum q hq0 N
    _ = ∑ k ∈ Finset.range (N + 1), entry821_eightCutoffTerm q N k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact entry821_eightEndpointTerm_eq_cutoffTerm q hq hq0 N k hkN

/-- The Stage B 4φ3 sum at v = 0 equals the cutoff sum. -/
private theorem entry821_stageB_vFourSum_zero_eq_cutoff_sum
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    entry821_stageB_vFourSum q 0 N =
      ∑ k ∈ Finset.range (N + 1), entry821_fourCutoffTerm q N k := by
  calc
    entry821_stageB_vFourSum q 0 N =
      ∑ k ∈ Finset.range (N + 1), entry821_fourEndpointTerm q N k := by
      exact entry821_stageB_vFourSum_zero_eq_finiteSum q hq0 N
    _ = ∑ k ∈ Finset.range (N + 1), entry821_fourCutoffTerm q N k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact entry821_fourEndpointTerm_eq_cutoffTerm q hq hq0 N k hkN

/-- The finite-N identity with finite sums and prefactor cleared. -/
private theorem entry821_stageB_finiteSum_identity
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    RNotes.Upstream.finiteQPoch (omega * q) q N *
      (∑ k ∈ Finset.range (N + 1), entry821_eightEndpointTerm q N k) =
      ∑ k ∈ Finset.range (N + 1), entry821_fourEndpointTerm q N k := by
  have hstage :=
    entry821_stageB_v_limit_unconditional q hq hq0 N
      (entry821_stageB_hden8_zero q hq N)
      (entry821_stageB_hden4_zero q hq hq0 N)
      (entry821_stageB_hdenPref_zero q hq N)
  rw [entry821_stageB_vEightSum_zero_eq_finiteSum q hq0 N,
      entry821_stageB_vFourSum_zero_eq_finiteSum q hq0 N,
      entry821_stageB_vPrefactor_zero q N] at hstage
  have hP : RNotes.Upstream.finiteQPoch (omega * q) q N ≠ 0 := by
    have hωq : ‖omega * q‖ < 1 := by
      simpa [norm_mul, omega_norm_one] using hq
    exact finiteQPoch_ne_zero_of_norm_lt_one (omega * q) q hωq hq N
  calc
    RNotes.Upstream.finiteQPoch (omega * q) q N *
        (∑ k ∈ Finset.range (N + 1), entry821_eightEndpointTerm q N k) =
        RNotes.Upstream.finiteQPoch (omega * q) q N *
          ((1 / RNotes.Upstream.finiteQPoch (omega * q) q N) *
            (∑ k ∈ Finset.range (N + 1), entry821_fourEndpointTerm q N k)) := by
      rw [hstage]
    _ = ∑ k ∈ Finset.range (N + 1), entry821_fourEndpointTerm q N k := by
      field_simp [hP]

/-- The finite (omega*q;q)_N tends to the infinite product. -/
private theorem entry821_omegaFinitePoch_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => RNotes.Upstream.finiteQPoch (omega * q) q N)
      atTop (nhds (qPochInf (omega * q) q)) := by
  simpa [qPochInf_eq_qPochhammerInfinity] using
    RNotes.tendsto_finiteQPoch_atTop (omega * q) q hq

/-! ### N → ∞ assembly -/

/-- The limiting Watson identity in limit-term form. -/
private theorem entry821_limitingWatson_limitTerms
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' k : ℕ, entry821_fourLimitTerm q k) =
      qPochInf (omega * q) q * (∑' k : ℕ, entry821_eightLimitTerm q k) := by
  have hP := entry821_omegaFinitePoch_tendsto q hq
  have h8 := entry821_eightFiniteSum_tendsto q hq hq0
  have h4 := entry821_fourFiniteSum_tendsto q hq hq0

  have hleft :
      Tendsto
        (fun N : ℕ =>
          RNotes.Upstream.finiteQPoch (omega * q) q N *
            (∑ k ∈ Finset.range (N + 1), entry821_eightEndpointTerm q N k))
        atTop
        (nhds (qPochInf (omega * q) q * (∑' k : ℕ, entry821_eightLimitTerm q k))) :=
    hP.mul h8

  have hEq :
      ∀ N : ℕ,
        RNotes.Upstream.finiteQPoch (omega * q) q N *
          (∑ k ∈ Finset.range (N + 1), entry821_eightEndpointTerm q N k) =
        ∑ k ∈ Finset.range (N + 1), entry821_fourEndpointTerm q N k := by
    intro N
    have hstage :=
      entry821_stageB_v_limit_unconditional q hq hq0 N
        (entry821_stageB_hden8_zero q hq N)
        (entry821_stageB_hden4_zero q hq hq0 N)
        (entry821_stageB_hdenPref_zero q hq N)
    rw [entry821_stageB_vEightSum_zero_eq_finiteSum q hq0 N,
        entry821_stageB_vFourSum_zero_eq_finiteSum q hq0 N,
        entry821_stageB_vPrefactor_zero q N] at hstage
    have hP : RNotes.Upstream.finiteQPoch (omega * q) q N ≠ 0 := by
      have hωq : ‖omega * q‖ < 1 := by
        simpa [norm_mul, omega_norm_one] using hq
      exact finiteQPoch_ne_zero_of_norm_lt_one (omega * q) q hωq hq N
    calc
      RNotes.Upstream.finiteQPoch (omega * q) q N *
          (∑ k ∈ Finset.range (N + 1), entry821_eightEndpointTerm q N k) =
          RNotes.Upstream.finiteQPoch (omega * q) q N *
            ((1 / RNotes.Upstream.finiteQPoch (omega * q) q N) *
              (∑ k ∈ Finset.range (N + 1), entry821_fourEndpointTerm q N k)) := by
        rw [hstage]
      _ = ∑ k ∈ Finset.range (N + 1), entry821_fourEndpointTerm q N k := by
        field_simp [hP]

  have hright :
      Tendsto
        (fun N : ℕ =>
          RNotes.Upstream.finiteQPoch (omega * q) q N *
            (∑ k ∈ Finset.range (N + 1), entry821_eightEndpointTerm q N k))
        atTop
        (nhds (∑' k : ℕ, entry821_fourLimitTerm q k)) :=
    h4.congr' (Eventually.of_forall fun N => (hEq N).symm)

  exact (tendsto_nhds_unique hleft hright).symm

/-- The limiting Watson identity at q = 0. -/
private theorem entry821_limitingWatson_limitTerms_zero (hq : ‖(0 : ℂ)‖ < 1) :
    (∑' k : ℕ, entry821_fourLimitTerm 0 k) =
      qPochInf (omega * 0) 0 * (∑' k : ℕ, entry821_eightLimitTerm 0 k) := by
  have hFour :
      (∑' k : ℕ, entry821_fourLimitTerm 0 k) = entry821_lhs 0 := by
    rw [entry821_fourLimitSeries_eq_lhs 0 hq]
  have hEight :
      (∑' k : ℕ, entry821_eightLimitTerm 0 k) =
        RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (0 ^ 3) (0 ^ 2) := by
    rw [entry821_eightLimitSeries_eq_eulerProductSeries 0 hq]
  rw [hFour, hEight]
  exact entry821_lhs_eq_omega_qPochInf_times_eulerProductSeries_zero

/-! ### The main interface theorem -/

/-- The limiting Watson identity with omega specialization. -/
theorem entry821_limitingWatson_omega
    (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' k : ℕ, (-omega) ^ k * q ^ (k * (k + 1) / 2) /
      (RNotes.Upstream.finiteQPoch q q k * RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)) =
      qPochInf (omega * q) q *
      (∑' k : ℕ, (-1) ^ k * q ^ (k * (3 * k + 1) / 2) /
        (RNotes.Upstream.finiteQPoch q q k *
         RNotes.Upstream.finiteQPoch (omega * q) q k *
         RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)) := by
  have hFour :
      (∑' k : ℕ, (-omega) ^ k * q ^ (k * (k + 1) / 2) /
        (RNotes.Upstream.finiteQPoch q q k * RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k))
        = ∑' k : ℕ, entry821_fourLimitTerm q k := by
    rw [entry821_fourInfiniteSeries_eq_lhs q hq]
    rw [entry821_fourLimitSeries_eq_lhs q hq]

  have hEight :
      (∑' k : ℕ, (-1) ^ k * q ^ (k * (3 * k + 1) / 2) /
        (RNotes.Upstream.finiteQPoch q q k *
         RNotes.Upstream.finiteQPoch (omega * q) q k *
         RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k))
        = ∑' k : ℕ, entry821_eightLimitTerm q k := by
    rw [entry821_eightInfiniteSeries_eq_eulerProductSeries q hq]
    rw [entry821_eightLimitSeries_eq_eulerProductSeries q hq]

  rw [hFour, hEight]

  by_cases hq0 : q = 0
  · subst q
    exact entry821_limitingWatson_limitTerms_zero hq
  · exact entry821_limitingWatson_limitTerms q hq hq0

/-! ## The main identity -/

/-- Entry 8.2.1 LHS equals (ωq;q)_∞ times eulerProductSeries(q³,q²).

This is the main Watson bridge theorem. The proof now uses:
1. The limiting Watson interface theorem (entry821_limitingWatson_omega)
2. The series identifications (entry821_fourInfiniteSeries_eq_lhs,
   entry821_eightInfiniteSeries_eq_eulerProductSeries)

The t-deformation machinery (Steps 4-6.7) is quarantined and no longer used.
See Q8158 for the architectural rationale.
-/
theorem entry821_lhs_eq_omega_qPochInf_times_eulerProductSeries
    (q : ℂ) (hq : ‖q‖ < 1) (hreg : Regular q) :
    entry821_lhs q = qPochInf (omega * q) q * RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) (q ^ 2) := by
  -- Use the limiting Watson interface theorem
  have hwatson := entry821_limitingWatson_omega q hq
  -- Rewrite using the series identifications
  calc
    entry821_lhs q =
      (∑' k : ℕ, (-omega) ^ k * q ^ (k * (k + 1) / 2) /
        (RNotes.Upstream.finiteQPoch q q k * RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)) := by
      rw [entry821_fourInfiniteSeries_eq_lhs q hq]
    _ = qPochInf (omega * q) q *
        (∑' k : ℕ, (-1) ^ k * q ^ (k * (3 * k + 1) / 2) /
          (RNotes.Upstream.finiteQPoch q q k *
           RNotes.Upstream.finiteQPoch (omega * q) q k *
           RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q k)) := by
      rw [hwatson]
    _ = qPochInf (omega * q) q * RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) (q ^ 2) := by
      rw [entry821_eightInfiniteSeries_eq_eulerProductSeries q hq]

/-- Entry 8.2.1: cubic theta function identity.

This entry is Ramanujan's cubic theta function identity from Andrews-Berndt Part I,
printed page 203, equation (8.2.10):

  ∑' n : ℕ, (-ω)^n q^{n(n+1)/2} (ωq;q)_n / (q^3;q^3)_n = (ωq;q)_∞ (q^2;q^3)_∞

where ω = exp(2πi/3) is the primitive cube root of unity.

The proof uses:
1. The limiting Watson interface theorem (entry821_limitingWatson_omega)
2. The Watson bridge (entry821_lhs_eq_omega_qPochInf_times_eulerProductSeries)
3. The Euler product identity (eulerProductSeries_eq_product)
-/
theorem entry_8_2_1
    (q : ℂ) (hq : ‖q‖ < 1) (_ : Regular q) :
    literalStatement q := by
  intro hq' hreg'
  -- Strategy (Q8100):
  -- 1. Use entry821_lhs_eq_omega_qPochInf_times_eulerProductSeries (Watson bridge)
  -- 2. Apply eulerProductSeries_eq_product at Q=q^3, z=q^2
  -- 3. Simplify to get the final result
  have h_watson := entry821_lhs_eq_omega_qPochInf_times_eulerProductSeries q hq' hreg'
  have h_euler : RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) (q ^ 2) =
      qPochInf (q ^ 2) (q ^ 3) := by
    -- Apply eulerProductSeries_eq_product at Q=q^3, z=q^2
    have hq3 : ‖q ^ 3‖ < 1 := by
      calc
        ‖q ^ 3‖ = ‖q‖ ^ 3 := by rw [norm_pow]
        _ < 1 ^ 3 := by gcongr
        _ = 1 := by norm_num
    rw [RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries_eq_product (q ^ 3) (q ^ 2) hq3]
    -- Now we have qPochhammerInfinity (q^2) (q^3), need to convert to qPochInf
    rw [← qPochInf_eq_qPochhammerInfinity (q ^ 2) (q ^ 3)]
  -- Now use the Watson bridge and Euler product to prove the statement
  calc
    (∑' n : ℕ, (-omega) ^ n * q ^ (n * (n + 1) / 2) * RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (omega * q) q n /
        RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n) = entry821_lhs q := by
      unfold entry821_lhs entry821_lhs_term
      rfl
    _ = qPochInf (omega * q) q * RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) (q ^ 2) :=
      h_watson
    _ = qPochInf (omega * q) q * qPochInf (q ^ 2) (q ^ 3) := by rw [h_euler]

/-! ## Entry 8.2.1 with omega^2 (for confluentF_sVal_one) -/

/-- The Entry 8.2.1 identity with omega replaced by omega^2.
    This is used to prove confluentF_sVal_one. -/
noncomputable def entry821_lhs_omega_sq (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-omega ^ 2) ^ n * q ^ (n * (n + 1) / 2) * Entry_8_2_1.qPoch (omega ^ 2 * q) q n / Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n

/-- Complex conjugate of omega is omega^2. -/
lemma conj_omega : conj omega = omega ^ 2 := by
  have hn : ‖omega‖ = 1 := by
    unfold omega
    rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h1 : omega * conj omega = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  have h0 : omega ≠ 0 := by unfold omega; exact Complex.exp_ne_zero _
  have h2 : omega * omega ^ 2 = 1 := by rw [← pow_succ']; exact omega_cubed
  exact mul_left_cancel₀ h0 (h1.trans h2.symm)

/-- Entry 8.2.1 with omega^2: the series identity.
    ∑' n, (-omega^2)^n * q^(n(n+1)/2) * (omega^2*q;q)_n / (q^3;q^3)_n = (omega^2*q;q)_∞ * (q^2;q^3)_∞

    Proof by complex conjugation:
    1. Apply entry_8_2_1 at conj q (since ‖conj q‖ = ‖q‖ < 1)
    2. Apply conj to both sides
    3. Use conj omega = omega^2 and conj commutes with sums/products -/
theorem entry_8_2_1_omega_sq (q : ℂ) (hq : ‖q‖ < 1) (hreg : Regular q) :
    entry821_lhs_omega_sq q = qPochInf (omega ^ 2 * q) q * qPochInf (q ^ 2) (q ^ 3) := by
  have conj_qPoch : ∀ (a x : ℂ) (n : ℕ), conj (Entry_8_2_1.qPoch a x n) = Entry_8_2_1.qPoch (conj a) (conj x) n := by
    intro a x n
    simp only [Entry_8_2_1.qPoch, map_prod, map_sub, map_one, map_mul, map_pow]
  have conj_qPochInf : ∀ a x : ℂ, conj (qPochInf a x) = qPochInf (conj a) (conj x) := by
    intro a x
    unfold qPochInf
    rw [Function.LeftInverse.map_tprod (g := starRingEnd ℂ) _ Complex.continuous_conj
      Complex.continuous_conj Complex.conj_conj]
    simp only [map_sub, map_one, map_mul, map_pow]
  have hq' : ‖conj q‖ < 1 := by rwa [Complex.norm_conj]
  have hreg' : Regular (conj q) := by
    intro n h
    apply hreg n
    have h' := congrArg conj h
    rwa [map_zero, conj_qPoch, map_pow, Complex.conj_conj] at h'
  have h := congrArg conj (entry_8_2_1 (conj q) hq' hreg' hq' hreg')
  rw [Complex.conj_tsum, map_mul, conj_qPochInf, conj_qPochInf] at h
  simp only [map_mul, map_pow, Complex.conj_conj, conj_omega] at h
  rw [← h]
  unfold entry821_lhs_omega_sq
  refine tsum_congr fun n => ?_
  simp only [map_div₀, map_mul, map_pow, map_neg, conj_qPoch, conj_omega, Complex.conj_conj]

end RNotes.PartI.Chapter08.Entry_8_2_1_Proof


