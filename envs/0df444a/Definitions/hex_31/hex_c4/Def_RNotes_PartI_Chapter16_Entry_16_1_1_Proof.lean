-- Prove2me | Definitions.hex_31.hex_c4.Def_RNotes_PartI_Chapter16_Entry_16_1_1_Proof
-- name    : RNotes_PartI_Chapter16_Entry_16_1_1_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:41:17.049094+00:00
-- url     : https://prove2.me/theorems/31c42d4c-0d37-5e0a-8c78-403584e8796f
-- title:
--   Lost Notebook formalization support module PartI.Chapter16.Entry_16_1_1_Proof
-- statement:
--   Support module `RNotes.PartI.Chapter16.Entry_16_1_1_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter16.Entry_16_1_1_Proof of the rnote repository at 70aab5fc.

import Definitions.hex_87.hex_ed.Def_RNotes_PartI_Chapter16_Entry_16_1_1
import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 16.1.1 Proof

Ramanujan's first Gaussian integral of an infinite q-product from
Andrews-Berndt Part I, printed page 367, equation (16.1.3).

## Proof strategy

1. Expand the q-Pochhammer product using Euler's identity:
   `(-a*q*exp(2kx); q)_∞ = Σ a^n * exp(2knx) * q^(n(n+1)/2) / (q;q)_n`

2. Interchange integral and sum using dominated convergence (requires ρ < 1)

3. Evaluate each Gaussian integral using `integral_cexp_quadratic`:
   `∫ exp(-x² + 2(m+nk)x) dx = √π * exp((m+nk)²)`

4. The final sum matches the RHS of the statement.
-/

namespace RNotes.PartI.Chapter16.Entry_16_1_1_Proof

open RNotes.PartI.Chapter16.Entry_16_1_1
open RNotes
open RNotes.PartII.Chapter01
open scoped BigOperators
open MeasureTheory

/-! ## Auxiliary definitions -/

/-- The integrand F(x) = exp(-x^2 + 2mx) * qPochhammerInfinity(-a*q*exp(2kx), q). -/
noncomputable def F (a q : ℂ) (m k : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
    qPochhammerInfinity (-a * q * Complex.exp (2 * k * x)) q

/-- The n-th term after Euler expansion. -/
noncomputable def F_n (a q : ℂ) (m k : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n *
    Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x)

/-- The geometric ratio ρ = ‖a‖ * exp(2mk - k²). -/
noncomputable def rho (a : ℂ) (m k : ℝ) : ℝ :=
  ‖a‖ * Real.exp (2 * m * k - k ^ 2)

/-! ## Lemma: q is in the unit disk when k ≠ 0 -/

lemma q_in_unit_disk (a q : ℂ) (m k : ℝ) (hk : k ≠ 0) (h : printedDomain a k q) :
    ‖q‖ < 1 := by
  rcases h with ⟨_, hq_def⟩
  rw [hq_def]
  have hexp : ‖Complex.exp (-2 * (k : ℂ) ^ 2)‖ = Real.exp (-2 * k ^ 2) := by
    rw [Complex.norm_exp]
    norm_cast
    <;> ring_nf
  rw [hexp]
  have hneg2 : -2 * k ^ 2 < 0 := by
    have : k ^ 2 > 0 := sq_pos_of_ne_zero hk
    nlinarith
  exact Real.exp_lt_one_iff.mpr hneg2

/-! ## Helper lemma: finiteQFactorial equals RNotesQseries.qPochhammer -/

lemma finiteQFactorial_eq_qPochhammer (q : ℂ) (n : ℕ) :
    finiteQFactorial q n = RNotesQseries.qPochhammer q n := by
  unfold finiteQFactorial
  induction n with
  | zero => simp
  | succ n ih =>
    simp [Finset.prod_range_succ, ih]
    <;> ring_nf

/-! ## Helper lemma: finiteQFactorial equals Upstream.finiteQPoch -/

lemma finiteQFactorial_eq_finiteQPoch (q : ℂ) (n : ℕ) :
    finiteQFactorial q n = RNotes.Upstream.finiteQPoch q q n := by
  rw [finiteQFactorial_eq_qPochhammer]
  exact (RNotesQseries.qPoch_q_eq_qPochhammer q n).symm

/-! ## Helper lemma: uniform bound on inverse of finiteQFactorial -/

lemma exists_finiteQFactorial_inv_norm_bound
    (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, ‖(finiteQFactorial q n)⁻¹‖ ≤ C := by
  have hinf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hinf
  refine ⟨C, ?_, ?_⟩
  · exact (norm_nonneg _).trans (hC 0)
  · intro n
    rw [finiteQFactorial_eq_finiteQPoch q n]
    exact hC n

/-! ## Helper lemma for Euler series term manipulation -/

/-- (exp(2kx))^n = exp(2knx) for real k, x and natural n. -/
lemma exp_pow_nat (k x : ℝ) (n : ℕ) :
    (Complex.exp (2 * k * x)) ^ n = Complex.exp (2 * k * n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    simp [Complex.exp_add, mul_add, add_mul]
    <;> ring_nf
    <;> norm_cast

/-! ## The Euler expansion lemma -/

/-- The q-Pochhammer product equals the Euler series at each x. -/
theorem qPoch_eq_eulerSeries (a q : ℂ) (m k : ℝ) (x : ℝ)
    (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-a * q * Complex.exp (2 * k * x)) q =
      ∑' n : ℕ, a ^ n * Complex.exp (2 * k * n * x) * q ^ (n * (n + 1) / 2) / finiteQFactorial q n := by
  have hq' : Entry_1_4_6.sourceDomain q := hq
  have h₁ : (-(a * Complex.exp (2 * k * x)) * q) = (-a * q * Complex.exp (2 * k * x)) := by
    ring_nf
  have h₂ := Entry_1_4_6.eulerParameterSeries_eq_product q (a * Complex.exp (2 * k * x)) hq'
  rw [h₁] at h₂
  rw [← h₂]
  simp [Entry_1_4_6.eulerParameterSeries, Entry_1_4_6.eulerParameterTerm]
  apply tsum_congr
  intro n
  -- eulerParameterTerm gives: (a*exp(2kx))^n * q^(triangular n) / qPochhammer q n
  -- We need: a^n * exp(2knx) * q^(n(n+1)/2) / finiteQFactorial q n
  have h_exp := exp_pow_nat k x n
  calc
    (a * Complex.exp (2 * k * x)) ^ n * q ^ RNotesQseries.triangular n /
        RNotesQseries.qPochhammer q n =
      a ^ n * (Complex.exp (2 * k * x)) ^ n * q ^ RNotesQseries.triangular n /
        RNotesQseries.qPochhammer q n := by
        rw [mul_pow]
    _ = a ^ n * Complex.exp (2 * k * n * x) * q ^ RNotesQseries.triangular n /
        RNotesQseries.qPochhammer q n := by
        rw [h_exp]
    _ = a ^ n * Complex.exp (2 * k * n * x) * q ^ (n * (n + 1) / 2) /
        RNotesQseries.qPochhammer q n := by
        simp [RNotesQseries.triangular]
        <;> ring_nf
    _ = a ^ n * Complex.exp (2 * k * n * x) * q ^ (n * (n + 1) / 2) /
        finiteQFactorial q n := by
        rw [finiteQFactorial_eq_qPochhammer]

/-! ## Pointwise equality of F and the series of F_n -/

/-- F(x) = Σ F_n(x) pointwise. -/
theorem F_eq_tsum_F_n (a q : ℂ) (m k : ℝ) (x : ℝ)
    (h_dom : printedDomain a k q) (hk : k ≠ 0) :
    F a q m k x = ∑' n : ℕ, F_n a q m k n x := by
  have hq : ‖q‖ < 1 := q_in_unit_disk a q m k hk h_dom
  calc
    F a q m k x =
        Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
          qPochhammerInfinity (-a * q * Complex.exp (2 * k * x)) q := by rfl
    _ = Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
          ∑' n : ℕ, a ^ n * Complex.exp (2 * k * n * x) * q ^ (n * (n + 1) / 2) / finiteQFactorial q n := by
      rw [qPoch_eq_eulerSeries a q m k x hq]
    _ = ∑' n : ℕ, Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
          (a ^ n * Complex.exp (2 * k * n * x) * q ^ (n * (n + 1) / 2) / finiteQFactorial q n) := by
      rw [tsum_mul_left]
    _ = ∑' n : ℕ, F_n a q m k n x := by
      apply tsum_congr
      intro n
      dsimp [F_n]
      -- Combine the exponentials:
      -- exp(-x^2 + 2mx) * exp(2knx) = exp(-x^2 + 2mx + 2knx) = exp(-x^2 + 2(m+nk)x)
      have h_exp_add : Complex.exp (-(x : ℂ) ^ 2 + 2 * (m : ℂ) * (x : ℂ)) * Complex.exp (2 * (k : ℂ) * (n : ℂ) * (x : ℂ)) =
          Complex.exp (-(x : ℂ) ^ 2 + 2 * ((m + n * k) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]
        ring_nf
      calc
        Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
            (a ^ n * Complex.exp (2 * k * n * x) * q ^ (n * (n + 1) / 2) / finiteQFactorial q n) =
          a ^ n * (Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) * Complex.exp (2 * k * n * x)) *
            q ^ (n * (n + 1) / 2) / finiteQFactorial q n := by
            ring_nf
        _ = a ^ n * Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x) *
            q ^ (n * (n + 1) / 2) / finiteQFactorial q n := by
            rw [h_exp_add]
        _ = a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n *
            Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x) := by
            ring_nf

/-! ## Gaussian integral evaluation using Mathlib -/

/-- The Gaussian integral ∫ exp(-x² + 2cx) dx = √π * exp(c²). -/
theorem gaussian_integral_shifted (m k : ℝ) (n : ℕ) :
    ∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x) ∂volume =
      Real.sqrt Real.pi * Complex.exp ((m + n * k) ^ 2) := by
  have h₄ : (fun x : ℝ => Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x)) =
      (fun x : ℝ => Complex.exp ((-1 : ℂ) * x ^ 2 + 2 * (m + n * k) * x + 0)) := by
    funext x
    ring_nf
  rw [h₄]
  have h₅ : ∫ x : ℝ, Complex.exp ((-1 : ℂ) * x ^ 2 + 2 * (m + n * k) * x + 0) ∂volume =
      (Real.pi / -(-1 : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (0 - (2 * (m + n * k)) ^ 2 / (4 * (-1 : ℂ))) := by
    rw [integral_cexp_quadratic (by norm_num) (2 * (m + n * k)) 0]
  rw [h₅]
  have h₆ : (Real.pi / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = Real.sqrt Real.pi := by
    have h₆₁ : (Real.pi / -(-1 : ℂ)) = (Real.pi : ℂ) := by norm_num
    rw [h₆₁]
    have h₆₂ : ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith [Real.pi_pos]) (1 / 2 : ℝ)]
    have h₆₃ : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h₆₃]
    rw [← h₆₂]
    norm_cast
    rw [Real.sqrt_eq_rpow]
  rw [h₆]
  have h₇ : (0 : ℂ) - (2 * (m + n * k)) ^ 2 / (4 * (-1 : ℂ)) = ((m + n * k) ^ 2 : ℂ) := by
    ring_nf
  rw [h₇]

/-! ## Integral of F_n -/

/-- The integral of F_n equals √π * exp((m+nk)²) * a^n * q^(n(n+1)/2) / (q;q)_n. -/
theorem F_n_integral (a q : ℂ) (m k : ℝ) (n : ℕ) :
    ∫ x : ℝ, F_n a q m k n x ∂volume =
      Real.sqrt Real.pi * Complex.exp ((m + n * k) ^ 2) *
        a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n := by
  dsimp [F_n]
  have h₁ :
      ∫ x : ℝ, (a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n) *
        Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x) ∂volume =
        (a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n) *
          ∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x) ∂volume := by
    rw [integral_const_mul]
  rw [h₁]
  -- Evaluate the Gaussian integral using gaussian_integral_shifted
  have h₂ : ∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x) ∂volume =
      Real.sqrt Real.pi * Complex.exp ((m + n * k) ^ 2) := by
    exact gaussian_integral_shifted m k n
  rw [h₂]
  field_simp [mul_assoc, mul_comm, mul_left_comm]

/-! ## L¹ bounds for dominated convergence -/

/-- Bound on the integral norm of F_n. -/
theorem F_n_integral_norm (a q : ℂ) (m k : ℝ) (n : ℕ) :
    ∫ x : ℝ, ‖F_n a q m k n x‖ ∂volume =
      Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) *
        ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖ := by
  have h₁ : ∀ x : ℝ, ‖F_n a q m k n x‖ =
      ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖ *
        Real.exp (-(x : ℝ) ^ 2 + 2 * (m + n * k) * x) := by
    intro x
    dsimp [F_n]
    -- Compute the norm step by step
    have h_coeff : ‖a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n‖ =
        ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖ := by
      simp [Complex.norm_div, Complex.norm_mul, Complex.norm_pow, Complex.norm_zpow]
    have h_exp : ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x)‖ =
        Real.exp (-(x : ℝ) ^ 2 + 2 * (m + n * k) * x) := by
      rw [Complex.norm_exp]
      norm_cast
      <;> ring_nf
    calc
      ‖(a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n) *
          Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x)‖ =
        ‖a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n‖ *
          ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x)‖ := by
        rw [Complex.norm_mul]
      _ = (‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖) *
          ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x)‖ := by
        rw [h_coeff]
      _ = (‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖) *
          Real.exp (-(x : ℝ) ^ 2 + 2 * (m + n * k) * x) := by
        rw [h_exp]
      _ = ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖ *
          Real.exp (-(x : ℝ) ^ 2 + 2 * (m + n * k) * x) := by
        ring_nf
  calc
    ∫ x : ℝ, ‖F_n a q m k n x‖ ∂volume =
        ∫ x : ℝ, (‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖) *
          Real.exp (-(x : ℝ) ^ 2 + 2 * (m + n * k) * x) ∂volume := by
      congr 1
      exact funext h₁
    _ = (‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖) *
          ∫ x : ℝ, Real.exp (-(x : ℝ) ^ 2 + 2 * (m + n * k) * x) ∂volume := by
      rw [integral_const_mul]
    _ = (‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖) *
          Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) := by
      have h₂ : ∫ x : ℝ, Real.exp (-(x : ℝ) ^ 2 + 2 * (m + n * k) * x) ∂volume =
          Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) := by
        have h₃ : (fun x : ℝ => Real.exp (-(x : ℝ) ^ 2 + 2 * (m + n * k) * x)) =
            (fun x : ℝ => Real.exp (-(x - (m + n * k)) ^ 2 + (m + n * k) ^ 2)) := by
          funext x
          ring
        rw [h₃]
        have h₄ : (fun x : ℝ => Real.exp (-(x - (m + n * k)) ^ 2 + (m + n * k) ^ 2)) =
            (fun x : ℝ => Real.exp ((m + n * k) ^ 2) * Real.exp (-(x - (m + n * k)) ^ 2)) := by
          funext x
          rw [Real.exp_add]
          ring
        rw [h₄]
        have h₅ : ∫ x : ℝ, Real.exp ((m + n * k) ^ 2) * Real.exp (-(x - (m + n * k)) ^ 2) ∂volume =
            Real.exp ((m + n * k) ^ 2) * ∫ x : ℝ, Real.exp (-(x - (m + n * k)) ^ 2) ∂volume := by
          rw [integral_const_mul]
        rw [h₅]
        have h₆ : ∫ x : ℝ, Real.exp (-(x - (m + n * k)) ^ 2) ∂volume =
            ∫ y : ℝ, Real.exp (-y ^ 2) ∂volume := by
          rw [integral_sub_right_eq_self (fun y => Real.exp (-y ^ 2)) (m + n * k)]
        rw [h₆]
        have h₇ : ∫ y : ℝ, Real.exp (-y ^ 2) ∂volume = Real.sqrt Real.pi := by
          have h₇₁ : (fun y : ℝ => Real.exp (-y ^ 2)) = (fun y : ℝ => Real.exp (-1 * y ^ 2)) := by
            funext y
            ring
          rw [h₇₁]
          rw [integral_gaussian (1 : ℝ)]
          <;> simp [Real.sqrt_div, Real.sqrt_one]
        rw [h₇]
        ring
      rw [h₂]
      ring
    _ = Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) *
          ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖ := by ring

/-! ## Summability of the L¹ norms -/

/-- The sum of L¹ norms converges when ρ < 1. -/
theorem summable_F_n_integral_norm (a q : ℂ) (m k : ℝ)
    (h_dom : printedDomain a k q) (hk : k ≠ 0) (hrho : rho a m k < 1) :
    Summable (fun n : ℕ => ∫ x : ℝ, ‖F_n a q m k n x‖ ∂volume) := by
  have h₁ : ∀ n : ℕ, ∫ x : ℝ, ‖F_n a q m k n x‖ ∂volume =
      Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) *
        ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖ := by
    intro n
    exact F_n_integral_norm a q m k n
  have h₂ : (fun n : ℕ => ∫ x : ℝ, ‖F_n a q m k n x‖ ∂volume) =
      (fun n : ℕ => Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) *
        ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖) := by
    funext n
    rw [h₁ n]
  rw [h₂]
  -- Show that the terms decay geometrically when ρ < 1
  -- The key is that exp((m+nk)²) = exp(m²) * exp(2mnk) * exp(n²k²)
  -- and ‖a‖^n * exp(2mnk) = (‖a‖ * exp(2mk))^n
  -- Since rho = ‖a‖ * exp(2mk - k²) < 1, we have ‖a‖ * exp(2mk) = rho * exp(k²)
  have h_q : ‖q‖ < 1 := q_in_unit_disk a q m k hk h_dom
  have h_qpos : 0 ≤ ‖q‖ := norm_nonneg _
  have h_a : 0 ≤ ‖a‖ := norm_nonneg _
  -- The terms are bounded by a geometric series
  -- Key insight: when q = exp(-2k²), we have ‖q‖ = exp(-2k²)
  -- So ‖q‖^(n(n+1)/2) = exp(-k² * n(n+1)) = exp(-k²n² - k²n)
  -- And exp((m+nk)²) = exp(m² + 2mnk + n²k²)
  -- So exp((m+nk)²) * ‖q‖^(n(n+1)/2) = exp(m²) * exp(2mnk) * exp(-k²n)
  -- Combined with ‖a‖^n, we get exp(m²) * (‖a‖ * exp(2mk) * exp(-k²))^n
  -- = exp(m²) * (‖a‖ * exp(2mk - k²))^n = exp(m²) * rho^n
  -- Since rho < 1, this is a convergent geometric series
  -- Also, 1/‖finiteQFactorial q n‖ ≤ 1 since each factor |1-q^j| ≥ 1-‖q‖ > 0
  have h_q_exp : q = Complex.exp (-2 * k ^ 2) := by
    have h₂ := h_dom
    simp [printedDomain] at h₂
    rw [h₂.right]
    congr 1
    <;> ring_nf
  have h_qnorm : ‖q‖ = Real.exp (-2 * k ^ 2) := by
    rw [h_q_exp]
    simp [Complex.norm_exp]
    <;> ring_nf
    <;> norm_cast
  -- Show the exact form: term = sqrt(pi) * exp(m²) * rho^n / ‖finiteQFactorial q n‖
  have h_term_eq : ∀ n : ℕ, Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) *
        ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖ =
      Real.sqrt Real.pi * Real.exp (m ^ 2) * (rho a m k) ^ n / ‖finiteQFactorial q n‖ := by
    intro n
    have h1 : (n * (n + 1) / 2 : ℕ) * 2 = n * (n + 1) := by
      have : n * (n + 1) % 2 = 0 := by
        have : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases this with (h | h) <;> simp [h, Nat.mul_mod, Nat.add_mod]
        <;> ring_nf at * <;> omega
      omega
    calc
      Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) *
          ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖ =
        Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) *
          ‖a‖ ^ n * (Real.exp (-2 * k ^ 2)) ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖ := by
        rw [h_qnorm]
      _ = Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) *
          ‖a‖ ^ n * Real.exp (-2 * k ^ 2 * (n * (n + 1) / 2 : ℝ)) / ‖finiteQFactorial q n‖ := by
        have h7 : (Real.exp (-2 * k ^ 2)) ^ (n * (n + 1) / 2) =
            Real.exp (↑(n * (n + 1) / 2) * (-2 * k ^ 2)) := by
          rw [← Real.exp_nat_mul]
        have h8 : (↑(n * (n + 1) / 2) : ℝ) * (-2 * k ^ 2) = -2 * k ^ 2 * (n * (n + 1) / 2 : ℝ) := by
          field_simp [Nat.cast_ne_zero]
          <;> norm_cast
          <;> rw [h1]
          <;> ring_nf
        rw [h7, h8]
        <;> ring_nf
      _ = Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) *
          ‖a‖ ^ n * Real.exp (-k ^ 2 * (n : ℝ) * ((n : ℝ) + 1)) / ‖finiteQFactorial q n‖ := by
        have h2 : (-2 * k ^ 2) * (n * (n + 1) / 2 : ℝ) = -k ^ 2 * (n : ℝ) * ((n : ℝ) + 1) := by
          field_simp [Nat.cast_ne_zero, show (2 : ℝ) ≠ 0 by norm_num]
          <;> norm_cast
          <;> rw [h1]
          <;> ring_nf
          <;> norm_cast
        rw [h2]
        <;> ring_nf
      _ = Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2 + -k ^ 2 * (n : ℝ) * ((n : ℝ) + 1)) *
          ‖a‖ ^ n / ‖finiteQFactorial q n‖ := by
        simp [Real.exp_add]
        <;> ring_nf
      _ = Real.sqrt Real.pi * Real.exp (m ^ 2 + 2 * m * (n : ℝ) * k - k ^ 2 * (n : ℝ)) *
          ‖a‖ ^ n / ‖finiteQFactorial q n‖ := by
        have h4 : (m + n * k) ^ 2 + -k ^ 2 * (n : ℝ) * ((n : ℝ) + 1) =
            m ^ 2 + 2 * m * (n : ℝ) * k - k ^ 2 * (n : ℝ) := by
          ring_nf
        rw [h4]
      _ = Real.sqrt Real.pi * Real.exp (m ^ 2 + (2 * m * k - k ^ 2) * (n : ℝ)) *
          ‖a‖ ^ n / ‖finiteQFactorial q n‖ := by
        have h5 : m ^ 2 + 2 * m * (n : ℝ) * k - k ^ 2 * (n : ℝ) =
            m ^ 2 + (2 * m * k - k ^ 2) * (n : ℝ) := by
          ring_nf
        rw [h5]
      _ = Real.sqrt Real.pi * (Real.exp (m ^ 2) * Real.exp ((2 * m * k - k ^ 2) * (n : ℝ))) *
          ‖a‖ ^ n / ‖finiteQFactorial q n‖ := by
        rw [Real.exp_add]
      _ = Real.sqrt Real.pi * Real.exp (m ^ 2) * Real.exp ((2 * m * k - k ^ 2) * (n : ℝ)) *
          ‖a‖ ^ n / ‖finiteQFactorial q n‖ := by
        ring_nf
      _ = Real.sqrt Real.pi * Real.exp (m ^ 2) * (Real.exp (2 * m * k - k ^ 2)) ^ n *
          ‖a‖ ^ n / ‖finiteQFactorial q n‖ := by
        have h6 : Real.exp ((2 * m * k - k ^ 2) * (n : ℝ)) = (Real.exp (2 * m * k - k ^ 2)) ^ n := by
          rw [show (2 * m * k - k ^ 2) * (n : ℝ) = (n : ℝ) * (2 * m * k - k ^ 2) by ring]
          rw [show (n : ℝ) * (2 * m * k - k ^ 2) = ↑n * (2 * m * k - k ^ 2) by norm_cast]
          rw [Real.exp_nat_mul]
        rw [h6]
      _ = Real.sqrt Real.pi * Real.exp (m ^ 2) *
          (Real.exp (2 * m * k - k ^ 2) * ‖a‖) ^ n / ‖finiteQFactorial q n‖ := by
        rw [mul_pow]
        <;> ring_nf
      _ = Real.sqrt Real.pi * Real.exp (m ^ 2) *
          (‖a‖ * Real.exp (2 * m * k - k ^ 2)) ^ n / ‖finiteQFactorial q n‖ := by
        congr 1
        <;> ring_nf
      _ = Real.sqrt Real.pi * Real.exp (m ^ 2) * (rho a m k) ^ n / ‖finiteQFactorial q n‖ := by
        rw [rho]
  -- Use the uniform bound on the inverse of finiteQFactorial
  -- Rewrite rho^n / ‖finiteQFactorial q n‖ = rho^n * ‖(finiteQFactorial q n)⁻¹‖
  -- and use the bound ‖(finiteQFactorial q n)⁻¹‖ ≤ C
  obtain ⟨C, hC0, hC⟩ := exists_finiteQFactorial_inv_norm_bound q h_q
  have h_summable : Summable (fun n : ℕ => Real.sqrt Real.pi * Real.exp (m ^ 2) *
        (rho a m k) ^ n / ‖finiteQFactorial q n‖) := by
    have hrho0 : 0 ≤ rho a m k := by
      rw [rho]
      positivity
    have hgeom : Summable (fun n : ℕ => (rho a m k) ^ n) :=
      summable_geometric_of_lt_one hrho0 hrho
    have hmajor : Summable (fun n : ℕ =>
        (Real.sqrt Real.pi * Real.exp (m ^ 2) * C) * (rho a m k) ^ n) :=
      hgeom.mul_left (Real.sqrt Real.pi * Real.exp (m ^ 2) * C)
    refine Summable.of_nonneg_of_le ?_ ?_ hmajor
    · intro n
      positivity
    · intro n
      calc
        Real.sqrt Real.pi * Real.exp (m ^ 2) * (rho a m k) ^ n / ‖finiteQFactorial q n‖
          = (Real.sqrt Real.pi * Real.exp (m ^ 2) * (rho a m k) ^ n) * ‖(finiteQFactorial q n)⁻¹‖ := by
            simp [div_eq_mul_inv, norm_inv]
        _ ≤ (Real.sqrt Real.pi * Real.exp (m ^ 2) * (rho a m k) ^ n) * C := by
            exact mul_le_mul_of_nonneg_left (hC n) (by positivity)
        _ = (Real.sqrt Real.pi * Real.exp (m ^ 2) * C) * (rho a m k) ^ n := by ring
  -- Apply the summability result
  -- We need to show Summable of the original expression
  -- Use h_term_eq to transform the goal
  have h_congr :
      (fun n : ℕ => Real.sqrt Real.pi * Real.exp ((m + n * k) ^ 2) *
        ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) / ‖finiteQFactorial q n‖) =
      (fun n : ℕ => Real.sqrt Real.pi * Real.exp (m ^ 2) *
        (rho a m k) ^ n / ‖finiteQFactorial q n‖) := by
    funext n
    rw [h_term_eq n]
  rw [h_congr]
  exact h_summable

/-! ## The main theorem -/

/-- Entry 16.1.1: Gaussian integral of q-product. -/
theorem entry_16_1_1
    (a q : ℂ) (m k : ℝ)
    (h_dom : printedDomain a k q)
    (hk : k ≠ 0)
    (hrho : rho a m k < 1) :
    literalStatement a q m k := by
  intro h'
  have h_pointwise : ∀ x : ℝ, F a q m k x = ∑' n : ℕ, F_n a q m k n x := by
    intro x
    exact F_eq_tsum_F_n a q m k x h_dom hk
  -- Use dominated convergence to interchange integral and sum
  have h_integral : ∫ x : ℝ, F a q m k x ∂volume =
      ∑' n : ℕ, ∫ x : ℝ, F_n a q m k n x ∂volume := by
    -- First rewrite F as the sum using h_pointwise
    have h₁ : ∫ x : ℝ, F a q m k x ∂volume = ∫ x : ℝ, (∑' n : ℕ, F_n a q m k n x) ∂volume := by
      congr 1
      ext x
      rw [h_pointwise x]
    rw [h₁]
    -- Use integral_tsum_of_summable_integral_norm which requires:
    -- 1. Each F_n is integrable
    -- 2. The sum of L¹ norms is summable
    have h₂ : ∀ n, Integrable (F_n a q m k n) := by
      intro n
      -- F_n is a constant times a Gaussian, which is integrable
      try dsimp [F_n]
      have h₃ : Integrable (fun x : ℝ => Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x)) := by
        have h₄ : (fun x : ℝ => Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + n * k) * x)) =
            (fun x : ℝ => Complex.exp ((-1 : ℂ) * x ^ 2 + 2 * (m + n * k) * x + 0)) := by
          funext x
          ring_nf
        rw [h₄]
        apply integrable_cexp_quadratic (by norm_num) (2 * (m + n * k)) 0
      exact h₃.const_mul (a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n)
    have h₃ : Summable (fun n : ℕ => ∫ x : ℝ, ‖F_n a q m k n x‖ ∂volume) :=
      summable_F_n_integral_norm a q m k h_dom hk hrho
    rw [integral_tsum_of_summable_integral_norm h₂ h₃]
  -- Compute each integral and sum
  have h_sum : ∑' n : ℕ, ∫ x : ℝ, F_n a q m k n x ∂volume =
      Real.sqrt Real.pi * ∑' n : ℕ, Complex.exp ((m + n * k) ^ 2) *
        a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n := by
    -- Use F_n_integral to compute each integral
    have h₁ : ∑' n : ℕ, ∫ x : ℝ, F_n a q m k n x ∂volume =
        ∑' n : ℕ, (Real.sqrt Real.pi * Complex.exp ((m + n * k) ^ 2) *
          a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n) := by
      apply tsum_congr
      intro n
      rw [F_n_integral a q m k n]
    rw [h₁]
    -- Factor out √π
    -- The term is √π * (exp(...) * a^n * q^... / finiteQFactorial)
    -- We need to show the inner sum is summable
    have h₂ : Summable (fun n : ℕ => Complex.exp ((m + n * k) ^ 2) *
        a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n) := by
      -- Use the fact that the L¹ norms are summable
      have h₃ : Summable (fun n : ℕ => ∫ x : ℝ, ‖F_n a q m k n x‖ ∂volume) :=
        summable_F_n_integral_norm a q m k h_dom hk hrho
      -- Each term's norm equals √π * exp((m+nk)²) * ‖a‖^n * ‖q‖^(n(n+1)/2) / ‖finiteQFactorial q n‖
      -- So the complex terms have norms bounded by (1/√π) times the L¹ norms
      have h₄ : ∀ n : ℕ, ‖Complex.exp ((m + n * k) ^ 2) *
          a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n‖ =
          (∫ x : ℝ, ‖F_n a q m k n x‖ ∂volume) / Real.sqrt Real.pi := by
        intro n
        have h₅ := F_n_integral_norm a q m k n
        field_simp [Real.sqrt_eq_rpow] at h₅ ⊢
        <;> simp_all [Complex.norm_mul, Complex.norm_div, Complex.norm_pow, Complex.norm_exp]
        <;> ring_nf
        <;> norm_cast
        <;> field_simp
        <;> ring_nf
      -- The sum of norms is summable (divided by √π)
      have h₅ : Summable (fun n : ℕ => ‖Complex.exp ((m + n * k) ^ 2) *
          a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n‖) := by
        have h₆ : (fun n : ℕ => ‖Complex.exp ((m + n * k) ^ 2) *
            a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n‖) =
            (fun n : ℕ => (∫ x : ℝ, ‖F_n a q m k n x‖ ∂volume) / Real.sqrt Real.pi) := by
          funext n
          rw [h₄ n]
        rw [h₆]
        exact h₃.div_const (Real.sqrt Real.pi)
      -- Absolute summability implies summability
      exact Summable.of_norm h₅
    -- Now factor out √π using tsum_mul_left
    -- First, reassociate the terms: √π * exp * a^n * q^... / finiteQFactorial
    -- = √π * (exp * a^n * q^... / finiteQFactorial)
    have h₃ : (∑' n : ℕ, (Real.sqrt Real.pi : ℂ) * Complex.exp ((m + n * k) ^ 2) *
        a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n) =
        ∑' n : ℕ, (Real.sqrt Real.pi : ℂ) * (Complex.exp ((m + n * k) ^ 2) *
          a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n) := by
      apply tsum_congr
      intro n
      ring_nf
    rw [h₃]
    -- Now use tsum_mul_left
    rw [tsum_mul_left]
  -- Combine to get the final result
  calc
    ∫ x : ℝ, F a q m k x ∂volume =
        ∑' n : ℕ, ∫ x : ℝ, F_n a q m k n x ∂volume := by
      exact h_integral
    _ = Real.sqrt Real.pi * ∑' n : ℕ, Complex.exp ((m + n * k) ^ 2) *
          a ^ n * q ^ (n * (n + 1) / 2) / finiteQFactorial q n := by
      exact h_sum
    _ = Real.sqrt Real.pi *
        ∑' n : ℕ, Complex.exp ((m + n * k : ℝ) ^ 2) * a ^ n *
          q ^ (n * (n + 1) / 2) / finiteQFactorial q n := by
      simp

end RNotes.PartI.Chapter16.Entry_16_1_1_Proof


