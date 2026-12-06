-- Prove2me | Definitions.hex_7f.hex_57.Def_RNotes_PartI_Chapter16_Entry_16_1_3_Proof
-- name    : RNotes_PartI_Chapter16_Entry_16_1_3_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:01:30.309774+00:00
-- url     : https://prove2.me/theorems/7f572204-7fa6-5952-a4d6-bdcce6b640db
-- title:
--   Lost Notebook formalization support module PartI.Chapter16.Entry_16_1_3_Proof
-- statement:
--   Support module `RNotes.PartI.Chapter16.Entry_16_1_3_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter16.Entry_16_1_3_Proof of the rnote repository at 70aab5fc.

import Definitions.hex_e7.hex_f2.Def_RNotes_PartI_Chapter16_Entry_16_1_3
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_a0.hex_ca.Def_RNotes_PartII_Chapter01_Entry_1_4_6
import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_1e.hex_0c.Def_RNotes_Foundation_QSeriesTheta
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 16.1.3 Proof

Reciprocal-product Gaussian integral from Andrews-Berndt Part I, printed
page 368, equation (16.1.5).

Proof strategy:
1. Expand 1/(a*exp(2ikx);q)_∞ using reciprocal Euler (q-binomial with A=0)
2. Prove L¹ summability of termwise integrals using ‖a‖<1
3. Apply integral-sum interchange
4. Evaluate each Gaussian with complex shift
5. Reassemble as Euler product (-a*t*exp(2imk);r)_∞
-/

namespace RNotes.PartI.Chapter16.Entry_16_1_3_Proof

open RNotes.PartI.Chapter16.Entry_16_1_3
open RNotes
open scoped BigOperators
open MeasureTheory

/-! ## Nome and auxiliary definitions -/

/-- The nome r = exp(-2k²) -/
noncomputable def r (k : ℝ) : ℂ := Complex.exp (-2 * (k : ℂ) ^ 2)

/-! ## Term definitions -/

/-- The n-th term of the reciprocal Euler expansion times the Gaussian -/
noncomputable def F (a : ℂ) (m k : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (a ^ n / Upstream.finiteQPoch (r k) (r k) n) * Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)

/-! ## Integrability of each term -/

/-- Each term F n is integrable -/
theorem F_integrable (a : ℂ) (m k : ℝ) (n : ℕ) :
    Integrable (F a m k n) := by
  -- F = (a^n / (r;r)_n) * exp(-x^2 + 2(m+ikn)x)
  -- The constant factor is integrable, so we need exp(-x^2 + 2(m+ikn)x) to be integrable
  -- This is exp(-1*x^2 + 2(m+ikn)*x + 0), so b=1, c=2(m+ikn), d=0
  have h : Integrable (fun x : ℝ => Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)) := by
    -- Rewrite the goal to match integrable_cexp_quadratic's form
    have h₁ : (fun x : ℝ => Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)) =
        (fun x : ℝ => Complex.exp ((-1 : ℂ) * x ^ 2 + 2 * (m + Complex.I * k * n) * x + 0)) := by
      funext x
      ring_nf
    rw [h₁]
    apply integrable_cexp_quadratic (by norm_num) (2 * (m + Complex.I * k * n)) 0
  -- F is a constant times this integrable function
  have h₂ : F a m k n = fun x : ℝ => (a ^ n / Upstream.finiteQPoch (r k) (r k) n) * Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x) := by
    funext x
    rfl
  rw [h₂]
  -- Multiplying an integrable function by a constant preserves integrability
  exact h.const_mul (a ^ n / Upstream.finiteQPoch (r k) (r k) n)

/-! ## L¹ norm of each term -/

/-- The L¹ norm of F n -/
theorem F_L1_norm (a : ℂ) (m k : ℝ) (n : ℕ) :
    ∫ x : ℝ, ‖F a m k n x‖ ∂volume =
      Real.sqrt Real.pi * Real.exp (m ^ 2) * ‖a‖ ^ n / ‖Upstream.finiteQPoch (r k) (r k) n‖ := by
  -- Expand F definition and separate the constant factor
  -- F a m k n x = (a^n / (r;r)_n) * exp(-x^2 + 2(m+ikn)x)
  -- ‖F‖ = ‖a^n / (r;r)_n‖ * ‖exp(-x^2 + 2(m+ikn)x)‖
  -- ‖exp(z)‖ = exp(re(z)), and re(-x^2 + 2(m+ikn)x) = -x^2 + 2mx
  -- ∫ ‖F‖ = ‖a‖^n / ‖(r;r)_n‖ * ∫ exp(-x^2 + 2mx) dx
  -- ∫ exp(-x^2 + 2mx) dx = exp(m^2) * ∫ exp(-(x-m)^2) dx = exp(m^2) * √π
  -- by translation invariance and integral_gaussian

  -- Step 1: Expand F and use norm_mul
  have h₁ : ∫ x : ℝ, ‖F a m k n x‖ ∂volume =
      ∫ x : ℝ, ‖(a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
        Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)‖ ∂volume := by
    simp [F]
  rw [h₁]

  have h₂ : ∫ x : ℝ, ‖(a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
      Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)‖ ∂volume =
      ∫ x : ℝ, ‖a ^ n / Upstream.finiteQPoch (r k) (r k) n‖ *
        ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)‖ ∂volume := by
    congr; ext x; rw [norm_mul]
  rw [h₂]

  -- Step 2: Factor out the constant
  have h₃ : ∫ x : ℝ, ‖a ^ n / Upstream.finiteQPoch (r k) (r k) n‖ *
      ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)‖ ∂volume =
      ‖a ^ n / Upstream.finiteQPoch (r k) (r k) n‖ *
        ∫ x : ℝ, ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)‖ ∂volume := by
    rw [integral_const_mul]
  rw [h₃]

  -- Step 3: Simplify the norm of the constant
  have h₄ : ‖a ^ n / Upstream.finiteQPoch (r k) (r k) n‖ = ‖a‖ ^ n / ‖Upstream.finiteQPoch (r k) (r k) n‖ := by
    simp [norm_pow]
  rw [h₄]

  -- Step 4: Compute the integral of the norm of the exponential
  -- ‖exp(z)‖ = exp(re(z)), and re(-x^2 + 2(m+ikn)x) = -x^2 + 2mx
  have h₅ : ∫ x : ℝ, ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)‖ ∂volume =
      Real.sqrt Real.pi * Real.exp (m ^ 2) := by
    -- Step 4a: Compute the real part of the exponent
    have h₅₁ : ∀ x : ℝ, Complex.re (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x) = -(x : ℝ) ^ 2 + 2 * m * x := by
      intro x
      simp [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, pow_two]
    -- Step 4b: Use Complex.norm_exp to convert ‖exp(z)‖ to exp(re(z))
    have h₅₂ : (fun x : ℝ => ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)‖) =
        (fun x : ℝ => Real.exp (-(x : ℝ) ^ 2 + 2 * m * x)) := by
      funext x
      rw [Complex.norm_exp]
      rw [h₅₁ x]
    -- Step 4c: Rewrite the integral
    have h₅₃ : ∫ x : ℝ, ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)‖ ∂volume =
        ∫ x : ℝ, Real.exp (-(x : ℝ) ^ 2 + 2 * m * x) ∂volume := by
      simp [h₅₂]
    rw [h₅₃]
    -- Step 4d: Complete the square: -x^2 + 2mx = -(x-m)^2 + m^2
    have h₅₄ : ∫ x : ℝ, Real.exp (-(x : ℝ) ^ 2 + 2 * m * x) ∂volume =
        Real.exp (m ^ 2) * ∫ x : ℝ, Real.exp (-(x - m) ^ 2) ∂volume := by
      have h₅₅ : (fun x : ℝ => Real.exp (-(x : ℝ) ^ 2 + 2 * m * x)) =
          (fun x : ℝ => Real.exp (m ^ 2) * Real.exp (-(x - m) ^ 2)) := by
        funext x
        have h₅₆ : -(x : ℝ) ^ 2 + 2 * m * x = -(x - m) ^ 2 + m ^ 2 := by ring
        rw [h₅₆]
        rw [Real.exp_add]
        ring_nf
      rw [h₅₅]
      rw [integral_const_mul]
    rw [h₅₄]
    -- Step 4e: Translation invariance: ∫ exp(-(x-m)²) dx = ∫ exp(-y²) dy = √π
    -- Use map_add_right_eq_self and integral_map
    have h₅₆ : ∫ x : ℝ, Real.exp (-(x - m) ^ 2) ∂volume = Real.sqrt Real.pi := by
      -- Use translation invariance of Lebesgue measure
      -- ∫ f(x-m) dx = ∫ f(y) dy via the substitution y = x - m
      -- Key insight: using integral_map with φ(t) = t - m
      -- ∫ f(y) ∂(φ_* volume) = ∫ f(φ(x)) ∂volume = ∫ f(x-m) ∂volume
      -- And by translation invariance: φ_* volume = volume
      -- So: ∫ f(y) ∂volume = ∫ f(x-m) ∂volume
      -- We use x - m = (-m) + x to apply map_add_left_eq_self
      have h₅₇ : Measure.map (fun t : ℝ => (-m) + t) volume = volume := by
        rw [map_add_left_eq_self]
      -- Now use integral_map to relate the integrals
      -- The function f(y) = exp(-y²) is continuous, hence strongly measurable
      have h₅₈ : Continuous (fun y : ℝ => Real.exp (-y ^ 2)) := by continuity
      have h₅₉ : ∫ y : ℝ, Real.exp (-y ^ 2) ∂Measure.map (fun t => (-m) + t) volume =
          ∫ x : ℝ, Real.exp (-((-m) + x) ^ 2) ∂volume := by
        -- Use integral_map with the continuous function
        rw [integral_map_of_stronglyMeasurable (measurable_const_add (-m)) h₅₈.stronglyMeasurable]
      rw [h₅₇] at h₅₉
      -- Simplify: -((-m) + x) ^ 2 = -(x - m) ^ 2
      -- Note: (-m) + x = x - m by ring
      have h₆₀ : ∀ x : ℝ, -((-m) + x) ^ 2 = -(x - m) ^ 2 := by
        intro x
        ring_nf
      have h₆₁ : (fun x : ℝ => Real.exp (-((-m) + x) ^ 2)) = (fun x : ℝ => Real.exp (-(x - m) ^ 2)) := by
        funext x
        rw [h₆₀ x]
      rw [h₆₁] at h₅₉
      -- Now h₅₉ says: ∫ exp(-y²) dy = ∫ exp(-(x-m)²) dx
      -- which is exactly what we want (up to variable renaming)
      rw [← h₅₉]
      -- Use integral_gaussian: ∫ exp(-1 * x^2) = √(π/1) = √π
      have h₆₂ : ∫ x : ℝ, Real.exp (-x ^ 2) ∂volume = ∫ x : ℝ, Real.exp (-1 * x ^ 2) ∂volume := by
        congr 1
        ext x
        ring_nf
      rw [h₆₂]
      rw [integral_gaussian (1 : ℝ)]
      norm_num
    rw [h₅₆]
    ring_nf
  rw [h₅]
  ring_nf

/-! ## Summability of L¹ norms -/

/-- The series of L¹ norms is summable when ‖a‖ < 1 -/
theorem L1_norms_summable (a : ℂ) (m k : ℝ) (h : ‖a‖ < 1) :
    Summable (fun n : ℕ => ∫ x : ℝ, ‖F a m k n x‖) := by
  -- Using F_L1_norm: ∫ ‖F n‖ = √π * exp(m²) * ‖a‖^n / ‖(r;r)_n‖
  -- We need to show that 1/‖(r;r)_n‖ is bounded
  -- Since r = exp(-2k²), we have ‖r‖ = exp(-2k²) ≤ 1
  -- For k ≠ 0, ‖r‖ < 1, so we can use exists_finiteQPoch_inv_norm_bound
  -- For k = 0, r = 1, and (1;1)_n = 0 for n ≥ 1, which is problematic
  -- But actually, when k = 0, the statement still makes sense as a limit

  -- Use F_L1_norm to rewrite the integral
  have h₂ : (fun n : ℕ => ∫ x : ℝ, ‖F a m k n x‖) =
      (fun n : ℕ => Real.sqrt Real.pi * Real.exp (m ^ 2) * ‖a‖ ^ n / ‖Upstream.finiteQPoch (r k) (r k) n‖) := by
    funext n
    rw [F_L1_norm]
  rw [h₂]

  -- Case analysis on k = 0
  by_cases hk : k = 0
  · -- Case k = 0: degenerate case, (1;1)_n = 0 for n ≥ 1
    subst hk
    simp [r]
    -- Now r = 1, and qPochhammer 1 n = 0 for n ≥ 1 (since qPoch 1 1 n = qPochhammer 1 n)
    -- The series reduces to just the n = 0 term
    have h₁ : (fun n : ℕ => Real.sqrt Real.pi * Real.exp (m ^ 2) * ‖a‖ ^ n / ‖RNotesQseries.qPochhammer (1 : ℂ) n‖) =
        (fun n : ℕ => if n = 0 then Real.sqrt Real.pi * Real.exp (m ^ 2) else 0) := by
      funext n
      by_cases hn : n = 0
      · -- n = 0: qPochhammer 1 0 = 1
        subst hn
        simp [RNotesQseries.qPochhammer_zero]
      · -- n ≥ 1: qPochhammer 1 n = 0
        have h₂ : ∃ m : ℕ, n = m + 1 := by
          use n - 1
          omega
        obtain ⟨m, hm⟩ := h₂
        rw [hm]
        have h₃ : RNotesQseries.qPochhammer (1 : ℂ) (m + 1) = 0 := by
          simp [RNotesQseries.qPochhammer_one_succ]
        rw [h₃]
        simp [norm_zero]
    rw [h₁]
    -- The series has only one nonzero term at n = 0
    -- Use the fact that a function with finite support is summable
    have h₂ : HasSum (fun n : ℕ => if n = 0 then Real.sqrt Real.pi * Real.exp (m ^ 2) else 0)
        (Finset.sum ({0} : Finset ℕ) (fun n => if n = 0 then Real.sqrt Real.pi * Real.exp (m ^ 2) else 0)) :=
      hasSum_sum_of_ne_finset_zero (by
        intro n hn
        by_cases h : n = 0
        · exfalso
          apply hn
          simp [Set.mem_singleton_iff, h]
        · simp [h])
    have h₃ : Finset.sum ({0} : Finset ℕ) (fun n => if n = 0 then Real.sqrt Real.pi * Real.exp (m ^ 2) else 0) =
        Real.sqrt Real.pi * Real.exp (m ^ 2) := by
      simp
    rw [h₃] at h₂
    exact h₂.summable
  · -- Case k ≠ 0: ‖r‖ < 1
    have h₃ : ‖r k‖ < 1 := by
      have h4 : 0 < k ^ 2 := by positivity
      rw [r, Complex.norm_exp, Real.exp_lt_one_iff]
      have : (-2 * (k : Complex) ^ 2) = ((-2 * k ^ 2 : Real) : Complex) := by push_cast; ring
      rw [this, Complex.ofReal_re]
      linarith
    -- Get the bound on 1/‖(r;r)_n‖
    have h₄ : qPochhammerInfinity (r k) (r k) ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_norm_lt_one (r k) (r k) h₃ h₃
    obtain ⟨C, hC⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (r k) (r k) h₃ h₄
    -- Show our series is bounded by a geometric series
    have h₅ : Summable (fun n : ℕ => Real.sqrt Real.pi * Real.exp (m ^ 2) * C * ‖a‖ ^ n) := by
      have h₆ : Summable (fun n : ℕ => ‖a‖ ^ n) :=
        summable_geometric_of_lt_one (norm_nonneg a) h
      exact Summable.mul_left (Real.sqrt Real.pi * Real.exp (m ^ 2) * C) h₆
    -- Comparison test
    have h₆ : ∀ n : ℕ, Real.sqrt Real.pi * Real.exp (m ^ 2) * ‖a‖ ^ n / ‖Upstream.finiteQPoch (r k) (r k) n‖ ≤
        Real.sqrt Real.pi * Real.exp (m ^ 2) * C * ‖a‖ ^ n := by
      intro n
      have h₇ : ‖(Upstream.finiteQPoch (r k) (r k) n)⁻¹‖ ≤ C := hC n
      calc
        Real.sqrt Real.pi * Real.exp (m ^ 2) * ‖a‖ ^ n / ‖Upstream.finiteQPoch (r k) (r k) n‖ =
            Real.sqrt Real.pi * Real.exp (m ^ 2) * (‖a‖ ^ n / ‖Upstream.finiteQPoch (r k) (r k) n‖) := by ring
        _ = Real.sqrt Real.pi * Real.exp (m ^ 2) * (‖a‖ ^ n * ‖(Upstream.finiteQPoch (r k) (r k) n)⁻¹‖) := by
          simp [div_eq_mul_inv, norm_inv]
        _ ≤ Real.sqrt Real.pi * Real.exp (m ^ 2) * (‖a‖ ^ n * C) := by gcongr
        _ = Real.sqrt Real.pi * Real.exp (m ^ 2) * C * ‖a‖ ^ n := by ring
    exact Summable.of_nonneg_of_le (fun n => by positivity) h₆ h₅

/-! ## Integral-sum interchange -/

/-- The integral of the sum equals the sum of the integrals -/
theorem integral_tsum_eq_tsum_integral (a : ℂ) (m k : ℝ) (h : ‖a‖ < 1) :
    ∫ x : ℝ, (∑' n : ℕ, F a m k n x) ∂volume = ∑' n : ℕ, ∫ x : ℝ, F a m k n x ∂volume := by
  -- Apply dominated convergence theorem via L¹ summability
  -- Use integral_tsum_of_summable_integral_norm which requires:
  -- 1. Each term F n is integrable (proven by F_integrable)
  -- 2. The L¹ norms are summable (proven by L1_norms_summable)
  have h₁ : ∀ n : ℕ, Integrable (F a m k n) := fun n => F_integrable a m k n
  have h₂ : Summable fun n : ℕ => ∫ x : ℝ, ‖F a m k n x‖ ∂volume :=
    L1_norms_summable a m k h
  rw [integral_tsum_of_summable_integral_norm h₁ h₂]

/-! ## Pointwise series expansion -/

/-- The reciprocal product equals the series pointwise -/
theorem reciprocal_euler_pointwise (a : ℂ) (m k : ℝ) (h : ‖a‖ < 1) (hk : k ≠ 0) (x : ℝ) :
    (∑' n : ℕ, F a m k n x) =
      Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) /
        qPochhammerInfinity (a * Complex.exp (2 * Complex.I * k * x))
          (Complex.exp (-2 * (k : ℂ) ^ 2)) := by
  -- F a m k n x = (a^n / (r;r)_n) * exp(-x^2 + 2(m+ikn)x)
  --              = exp(-x^2 + 2mx) * (a * exp(2ikx))^n / (r;r)_n
  -- Sum over n gives: exp(-x^2 + 2mx) * 1/(a*exp(2ikx);r)_∞
  -- by the reciprocal Euler identity (q-binomial with A=0)
  -- Step 1: Rewrite F to separate the exponential factor
  have h₁ : (∑' n : ℕ, F a m k n x) =
      ∑' n : ℕ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
        Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x) := by
    simp [F]
  rw [h₁]
  -- Step 2: Factor out exp(-x^2 + 2mx) from each term
  -- exp(-x^2 + 2(m+ikn)x) = exp(-x^2 + 2mx) * exp(2iknx)
  have h₂ : ∀ n : ℕ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
      Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x) =
      Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
        ((a * Complex.exp (2 * Complex.I * k * x)) ^ n / Upstream.finiteQPoch (r k) (r k) n) := by
    intro n
    have h₃ : Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x) =
        Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) * Complex.exp (2 * Complex.I * k * n * x) := by
      have h₄ : -(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x =
          (-(x : ℂ) ^ 2 + 2 * m * x) + 2 * Complex.I * k * n * x := by ring
      rw [h₄]
      rw [Complex.exp_add]
    rw [h₃]
    have h₅ : (a : ℂ) ^ n * Complex.exp (2 * Complex.I * k * n * x) =
        (a * Complex.exp (2 * Complex.I * k * x)) ^ n := by
      have h₆ : Complex.exp (2 * Complex.I * k * n * x) =
          Complex.exp (2 * Complex.I * k * x) ^ n := by
        have h₇ : (2 * Complex.I * k * n * x : ℂ) = (n : ℂ) * (2 * Complex.I * k * x) := by ring
        rw [h₇]
        rw [Complex.exp_nat_mul]
      rw [h₆]
      rw [← mul_pow]
    -- Now we have: a^n / (r;r)_n * exp(-x^2 + 2mx) * exp(2iknx)
    --            = exp(-x^2 + 2mx) * a^n * exp(2iknx) / (r;r)_n
    --            = exp(-x^2 + 2mx) * (a * exp(2ikx))^n / (r;r)_n
    calc
      (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
          (Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) * Complex.exp (2 * Complex.I * k * n * x)) =
          (a ^ n / Upstream.finiteQPoch (r k) (r k) n) * Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
            Complex.exp (2 * Complex.I * k * n * x) := by ring
      _ = Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
          (a ^ n / Upstream.finiteQPoch (r k) (r k) n) * Complex.exp (2 * Complex.I * k * n * x) := by ring
      _ = Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
          (a ^ n * Complex.exp (2 * Complex.I * k * n * x) / Upstream.finiteQPoch (r k) (r k) n) := by ring
      _ = Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
          ((a * Complex.exp (2 * Complex.I * k * x)) ^ n / Upstream.finiteQPoch (r k) (r k) n) := by
        rw [h₅]
  -- Step 3: Apply the term-wise equality to the sum
  have h₃ : (∑' n : ℕ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
      Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)) =
      ∑' n : ℕ, Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
        ((a * Complex.exp (2 * Complex.I * k * x)) ^ n / Upstream.finiteQPoch (r k) (r k) n) := by
    apply tsum_congr
    intro n
    rw [h₂ n]
  rw [h₃]
  -- Step 4: Factor out the constant exp(-x^2 + 2mx)
  have h₄ : (∑' n : ℕ, Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
      ((a * Complex.exp (2 * Complex.I * k * x)) ^ n / Upstream.finiteQPoch (r k) (r k) n)) =
      Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
        ∑' n : ℕ, (a * Complex.exp (2 * Complex.I * k * x)) ^ n / Upstream.finiteQPoch (r k) (r k) n := by
    rw [tsum_mul_left]
  rw [h₄]
  -- Step 5: Apply the q-binomial theorem with a = 0 to get the reciprocal Euler identity
  -- Let z = a * exp(2ikx) and q = r k = exp(-2k²)
  -- We have ‖q‖ < 1 since k ≠ 0, and ‖z‖ = ‖a‖ < 1
  let z : ℂ := a * Complex.exp (2 * Complex.I * k * x)
  let q : ℂ := r k
  have hq : ‖q‖ < 1 := by
    dsimp [q, r]
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have : (-2 * (k : Complex) ^ 2) = ((-2 * k ^ 2 : Real) : Complex) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    have h4 : 0 < k ^ 2 := by positivity
    linarith
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    calc
      ‖a * Complex.exp (2 * Complex.I * k * x)‖ = ‖a‖ * ‖Complex.exp (2 * Complex.I * k * x)‖ := by rw [norm_mul]
      _ = ‖a‖ * Real.exp (Complex.re (2 * Complex.I * k * x)) := by rw [Complex.norm_exp]
      _ = ‖a‖ * Real.exp 0 := by
        simp [Complex.I_re]
      _ = ‖a‖ := by rw [Real.exp_zero]; ring
      _ < 1 := h
  -- The q-binomial theorem with a = 0 gives:
  -- ∑' n, z^n / (q;q)_n = 1 / (z;q)_∞
  -- We need to show: ∑' n, z^n / finiteQPoch q q n = 1 / qPochhammerInfinity z q
  -- Using qBinomialTheorem: qBinomialSeries 0 q z = qPochhammerInfinity 0 q / qPochhammerInfinity z q = 1 / qPochhammerInfinity z q
  -- And qBinomialSeries 0 q z = ∑' n, qBinomialTerm 0 q z n = ∑' n, qBinomialCoefficient 0 q n * z^n
  -- And qBinomialCoefficient 0 q n = finiteQPoch 0 q n / finiteQPoch q q n = 1 / finiteQPoch q q n
  -- So ∑' n, z^n / finiteQPoch q q n = 1 / qPochhammerInfinity z q
  have h₅ : (∑' n : ℕ, z ^ n / Upstream.finiteQPoch q q n) = 1 / qPochhammerInfinity z q := by
    -- Use the q-binomial theorem
    have h₆ : qBinomialSeries 0 q z = qPochhammerInfinity (0 * z) q / qPochhammerInfinity z q := by
      apply qBinomialTheorem
      · exact hq
      · exact hz
    have h₇ : qPochhammerInfinity (0 * z) q = 1 := by
      simp [qPochhammerInfinity, qPochhammerFactor]
    rw [h₇] at h₆
    -- Show that qBinomialSeries 0 q z = ∑' n, z^n / finiteQPoch q q n
    have h₈ : qBinomialSeries 0 q z = ∑' n : ℕ, z ^ n / Upstream.finiteQPoch q q n := by
      unfold qBinomialSeries qBinomialTerm qBinomialCoefficient
      apply tsum_congr
      intro n
      have h₉ : Upstream.finiteQPoch 0 q n = 1 := by
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Upstream.finiteQPoch_succ, ih]
            ring
      rw [h₉]
      simp [div_eq_mul_inv, mul_comm]
    rw [h₈] at h₆
    exact h₆
  -- Substitute back z = a * exp(2ikx) and q = r k
  have h₆ : (∑' n : ℕ, (a * Complex.exp (2 * Complex.I * k * x)) ^ n / Upstream.finiteQPoch (r k) (r k) n) =
      1 / qPochhammerInfinity (a * Complex.exp (2 * Complex.I * k * x)) (r k) := by
    dsimp [z, q] at h₅
    exact h₅
  rw [h₆]
  -- Simplify: exp(-x^2 + 2mx) * (1 / (z;q)_∞) = exp(-x^2 + 2mx) / (z;q)_∞
  simp [div_eq_mul_inv, mul_assoc, r]
  <;> ring_nf

/-! ## Gaussian integral evaluation -/

/-- The integral of each term -/
theorem F_integral (a : ℂ) (m k : ℝ) (n : ℕ) :
    ∫ x : ℝ, F a m k n x ∂volume =
      (a ^ n / Upstream.finiteQPoch (r k) (r k) n) * Real.sqrt Real.pi * Complex.exp ((m + Complex.I * k * n) ^ 2) := by
  -- F a m k n x = (a^n / (r;r)_n) * exp(-x^2 + 2(m+ikn)x)
  -- ∫ exp(-x^2 + 2(m+ikn)x) dx = √π * exp((m+ikn)^2) by integral_cexp_quadratic
  -- Step 1: Expand F definition
  have h₁ : ∫ x : ℝ, F a m k n x ∂volume =
      ∫ x : ℝ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
        Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x) ∂volume := by
    simp [F]
  rw [h₁]
  -- Step 2: Factor out the constant
  have h₂ : ∫ x : ℝ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
      Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x) ∂volume =
      (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
        ∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x) ∂volume := by
    rw [integral_const_mul]
  rw [h₂]
  -- Step 3: Evaluate the Gaussian integral using integral_cexp_quadratic
  -- exp(-x^2 + 2(m+ikn)x) = exp(-1*x^2 + 2(m+ikn)*x + 0)
  -- integral_cexp_quadratic: ∫ exp(b*x^2 + c*x + d) = (π/(-b))^(1/2) * exp(d - c^2/(4*b))
  -- Here b=-1, c=2(m+ikn), d=0
  -- Result: (π/1)^(1/2) * exp(0 - (2(m+ikn))^2/(-4)) = √π * exp((m+ikn)^2)
  have h₃ : ∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x) ∂volume =
      Real.sqrt Real.pi * Complex.exp ((m + Complex.I * k * n) ^ 2) := by
    -- Rewrite to match integral_cexp_quadratic's form: exp(b*x^2 + c*x + d)
    have h₄ : (fun x : ℝ => Complex.exp (-(x : ℂ) ^ 2 + 2 * (m + Complex.I * k * n) * x)) =
        (fun x : ℝ => Complex.exp ((-1 : ℂ) * x ^ 2 + 2 * (m + Complex.I * k * n) * x + 0)) := by
      funext x
      ring_nf
    rw [h₄]
    -- Apply integral_cexp_quadratic with b=-1, c=2(m+ikn), d=0
    -- integral_cexp_quadratic requires b.re < 0, and (-1 : ℂ).re = -1 < 0
    have h₅ : ∫ x : ℝ, Complex.exp ((-1 : ℂ) * x ^ 2 + 2 * (m + Complex.I * k * n) * x + 0) ∂volume =
        (Real.pi / -(-1 : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (0 - (2 * (m + Complex.I * k * n)) ^ 2 / (4 * (-1 : ℂ))) := by
      rw [integral_cexp_quadratic (by norm_num) (2 * (m + Complex.I * k * n)) 0]
    rw [h₅]
    -- Simplify: (π/1)^(1/2) = √π and -c^2/(-4) = c^2/4
    have h₆ : (Real.pi / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = Real.sqrt Real.pi := by
      -- Real.pi / -(-1) = Real.pi / 1 = Real.pi
      have h₆₁ : (Real.pi / -(-1 : ℂ)) = (Real.pi : ℂ) := by norm_num
      rw [h₆₁]
      -- (Real.pi : ℂ) ^ (1/2 : ℂ) = √(Real.pi)
      -- Use Complex.ofReal_cpow: ((x^y : ℝ) : ℂ) = (x : ℂ) ^ (y : ℂ) for x ≥ 0
      -- The lemma gives us: (Real.pi : ℂ) ^ ((1/2 : ℝ) : ℂ) = (Real.pi ^ (1/2) : ℂ)
      have h₆₂ : ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (by linarith [Real.pi_pos]) (1 / 2 : ℝ)]
      -- Note: (1/2 : ℂ) = ((1/2 : ℝ) : ℂ)
      have h₆₃ : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [h₆₃]
      rw [← h₆₂]
      -- Now we have (Real.pi ^ (1/2) : ℂ) = (√(Real.pi) : ℂ)
      norm_cast
      rw [Real.sqrt_eq_rpow]
    rw [h₆]
    have h₇ : (0 : ℂ) - (2 * (m + Complex.I * k * n)) ^ 2 / (4 * (-1 : ℂ)) =
        (m + Complex.I * k * n) ^ 2 := by
      ring_nf
    rw [h₇]
  rw [h₃]
  ring_nf

/-! ## Summation of integrals -/

/-- The sum of integrals equals the RHS (k ≠ 0 case) -/
theorem tsum_integral_eq_rhs (a : ℂ) (m k : ℝ) (h : ‖a‖ < 1) (hk : k ≠ 0) :
    ∑' n : ℕ, ∫ x : ℝ, F a m k n x ∂volume =
      Real.sqrt Real.pi * Complex.exp (m ^ 2) *
        qPochhammerInfinity
          (-a * Complex.exp (-(k : ℂ) ^ 2 + 2 * Complex.I * m * k))
          (Complex.exp (-2 * (k : ℂ) ^ 2)) := by
  -- Proof strategy:
  -- 1. Use F_integral to rewrite each integral
  -- 2. Factor out √π and exp(m²)
  -- 3. The remaining sum is a theta-series: ∑ z^n * q^(n²/2) / (q;q)_n
  -- 4. Apply the theta-series identity: ∑ z^n * q^(n²/2) / (q;q)_n = (-z*√q; q)_∞
  -- 5. Simplify to get the RHS

  -- Step 1: Use F_integral to rewrite each integral
  have h₁ : (∑' n : ℕ, ∫ x : ℝ, F a m k n x ∂volume) =
      ∑' n : ℕ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
        Real.sqrt Real.pi * Complex.exp ((m + Complex.I * k * n) ^ 2) := by
    apply tsum_congr
    intro n
    rw [F_integral a m k n]
  rw [h₁]

  -- Step 2: Expand (m + i*k*n)² = m² + 2imkn - k²n²
  have h₂ : ∀ n : ℕ, (m + Complex.I * k * n : ℂ) ^ 2 =
      (m : ℂ) ^ 2 + 2 * Complex.I * m * k * n + Complex.I ^ 2 * (k : ℂ) ^ 2 * (n : ℂ) ^ 2 := by
    intro n
    ring_nf
  have h₃ : ∀ n : ℕ, Complex.exp ((m + Complex.I * k * n : ℂ) ^ 2) =
      Complex.exp (m ^ 2) * Complex.exp (2 * Complex.I * m * k * n) *
        Complex.exp (-(k : ℂ) ^ 2 * (n : ℂ) ^ 2) := by
    intro n
    have h₄ : (m + Complex.I * k * n : ℂ) ^ 2 =
        (m : ℂ) ^ 2 + 2 * Complex.I * m * k * n + Complex.I ^ 2 * (k : ℂ) ^ 2 * (n : ℂ) ^ 2 := h₂ n
    rw [h₄]
    -- Simplify I² = -1
    have h₅ : Complex.I ^ 2 * (k : ℂ) ^ 2 * (n : ℂ) ^ 2 = -(k : ℂ) ^ 2 * (n : ℂ) ^ 2 := by
      simp [Complex.I_mul_I]
      <;> ring_nf
    rw [h₅]
    -- Now split the exponential: exp(m² + 2imkn - k²n²) = exp(m²) * exp(2imkn) * exp(-k²n²)
    -- First group as exp(m² + (2imkn - k²n²))
    have h₆ : (m : ℂ) ^ 2 + 2 * Complex.I * m * k * n + -(k : ℂ) ^ 2 * (n : ℂ) ^ 2 =
        (m : ℂ) ^ 2 + (2 * Complex.I * m * k * n + -(k : ℂ) ^ 2 * (n : ℂ) ^ 2) := by ring
    rw [h₆]
    -- Apply exp_add twice
    rw [Complex.exp_add, Complex.exp_add]
    <;> ring_nf
  have h₄ : (∑' n : ℕ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
      Real.sqrt Real.pi * Complex.exp ((m + Complex.I * k * n) ^ 2)) =
      ∑' n : ℕ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
        Real.sqrt Real.pi * (Complex.exp (m ^ 2) * Complex.exp (2 * Complex.I * m * k * n) *
          Complex.exp (-(k : ℂ) ^ 2 * (n : ℂ) ^ 2)) := by
    apply tsum_congr
    intro n
    rw [h₃ n]
  rw [h₄]

  -- Step 3: Factor out √π * exp(m²)
  -- First rearrange the terms inside the sum
  have h₅ : (∑' n : ℕ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
      Real.sqrt Real.pi * (Complex.exp (m ^ 2) * Complex.exp (2 * Complex.I * m * k * n) *
        Complex.exp (-(k : ℂ) ^ 2 * (n : ℂ) ^ 2))) =
      ∑' n : ℕ, Real.sqrt Real.pi * Complex.exp (m ^ 2) *
        ((a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
          Complex.exp (2 * Complex.I * m * k * n) * Complex.exp (-(k : ℂ) ^ 2 * (n : ℂ) ^ 2)) := by
    apply tsum_congr
    intro n
    ring_nf
  rw [h₅]
  -- Now factor out the constant
  have h₆ : (∑' n : ℕ, Real.sqrt Real.pi * Complex.exp (m ^ 2) *
      ((a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
        Complex.exp (2 * Complex.I * m * k * n) * Complex.exp (-(k : ℂ) ^ 2 * (n : ℂ) ^ 2))) =
      Real.sqrt Real.pi * Complex.exp (m ^ 2) *
        ∑' n : ℕ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
          Complex.exp (2 * Complex.I * m * k * n) * Complex.exp (-(k : ℂ) ^ 2 * (n : ℂ) ^ 2) := by
    rw [tsum_mul_left]
  rw [h₆]

  -- Step 4: Show exp(-k²n²) = r^(n²/2) where r = exp(-2k²)
  -- Note: r = exp(-2k²), so r^(n²/2) = exp(-2k² * n²/2) = exp(-k²n²)
  have h₇ : ∀ n : ℕ, Complex.exp (-(k : ℂ) ^ 2 * (n : ℂ) ^ 2) =
      (r k : ℂ) ^ ((n : ℂ) ^ 2 / 2) := by
    intro n
    -- We want to show: exp(-k²n²) = r^(n²/2)
    -- Start from the RHS: r^(n²/2) = exp(-2k²)^(n²/2)
    -- = exp(log(exp(-2k²)) * n²/2) = exp(-2k² * n²/2) = exp(-k²n²)
    rw [r]
    -- Show log(exp(-2k²)) = -2k² (since -2k² is real)
    have h_k_sq_im : ((k : ℂ) ^ 2).im = 0 := by
      simp [Complex.ext_iff, pow_two, Complex.ofReal_re, Complex.ofReal_im]
      <;> ring_nf
      <;> norm_num
    have h_neg2k2_im : (-2 * (k : ℂ) ^ 2).im = 0 := by
      simp [Complex.ext_iff, Complex.im, Complex.ofReal_im, h_k_sq_im]
      <;> ring_nf
      <;> norm_num
    have h_log_exp : Complex.log (Complex.exp (-2 * (k : ℂ) ^ 2)) = -2 * (k : ℂ) ^ 2 := by
      apply Complex.log_exp
      · -- Show -π < 0
        rw [h_neg2k2_im]
        linarith [Real.pi_pos]
      · -- Show 0 ≤ π
        rw [h_neg2k2_im]
        linarith [Real.pi_pos]
    -- Use cpow_def_of_ne_zero: (exp x)^y = exp(log(exp x) * y)
    have h_exp_ne_zero : Complex.exp (-2 * (k : ℂ) ^ 2) ≠ 0 := Complex.exp_ne_zero _
    -- Show that (exp(-2k²))^(n²/2) = exp(-k²n²)
    have h_rhs : (Complex.exp (-2 * (k : ℂ) ^ 2)) ^ ((n : ℂ) ^ 2 / 2) =
        Complex.exp (-(k : ℂ) ^ 2 * (n : ℂ) ^ 2) := by
      calc
        (Complex.exp (-2 * (k : ℂ) ^ 2)) ^ ((n : ℂ) ^ 2 / 2) =
            Complex.exp (Complex.log (Complex.exp (-2 * (k : ℂ) ^ 2)) * ((n : ℂ) ^ 2 / 2)) := by
          rw [Complex.cpow_def_of_ne_zero h_exp_ne_zero]
        _ = Complex.exp ((-2 * (k : ℂ) ^ 2) * ((n : ℂ) ^ 2 / 2)) := by
          rw [h_log_exp]
        _ = Complex.exp (-(k : ℂ) ^ 2 * (n : ℂ) ^ 2) := by
          -- Simplify: -2 * k² * n²/2 = -k² * n²
          have : (-2 * (k : ℂ) ^ 2) * ((n : ℂ) ^ 2 / 2) = -(k : ℂ) ^ 2 * (n : ℂ) ^ 2 := by ring_nf
          rw [this]
    -- The goal is exp(-k²n²) = (exp(-2k²))^(n²/2), which is the symmetric of h_rhs
    rw [h_rhs.symm]
  have h₈ : (∑' n : ℕ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
      Complex.exp (2 * Complex.I * m * k * n) * Complex.exp (-(k : ℂ) ^ 2 * (n : ℂ) ^ 2)) =
      ∑' n : ℕ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
        Complex.exp (2 * Complex.I * m * k * n) * (r k : ℂ) ^ ((n : ℂ) ^ 2 / 2) := by
    apply tsum_congr
    intro n
    rw [h₇ n]
  rw [h₈]

  -- Step 5: Rewrite as theta-series form
  -- ∑ (a * exp(2imk))^n * r^(n²/2) / (r;r)_n
  have h₈ : (∑' n : ℕ, (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
      Complex.exp (2 * Complex.I * m * k * n) * (r k : ℂ) ^ ((n : ℂ) ^ 2 / 2)) =
      ∑' n : ℕ, (a * Complex.exp (2 * Complex.I * m * k)) ^ n *
        (r k : ℂ) ^ ((n : ℂ) ^ 2 / 2) / Upstream.finiteQPoch (r k) (r k) n := by
    apply tsum_congr
    intro n
    have h₉ : (a : ℂ) ^ n * Complex.exp (2 * Complex.I * m * k * n) =
        (a * Complex.exp (2 * Complex.I * m * k)) ^ n := by
      have h₁₀ : Complex.exp (2 * Complex.I * m * k * n) =
          Complex.exp (2 * Complex.I * m * k) ^ n := by
        have h₁₁ : (2 * Complex.I * m * k * n : ℂ) = (n : ℂ) * (2 * Complex.I * m * k) := by ring
        rw [h₁₁]
        rw [Complex.exp_nat_mul]
      rw [h₁₀]
      rw [← mul_pow]
    calc
      (a ^ n / Upstream.finiteQPoch (r k) (r k) n) *
          Complex.exp (2 * Complex.I * m * k * n) * (r k : ℂ) ^ ((n : ℂ) ^ 2 / 2) =
          (a ^ n * Complex.exp (2 * Complex.I * m * k * n) / Upstream.finiteQPoch (r k) (r k) n) *
            (r k : ℂ) ^ ((n : ℂ) ^ 2 / 2) := by ring
      _ = ((a * Complex.exp (2 * Complex.I * m * k)) ^ n / Upstream.finiteQPoch (r k) (r k) n) *
          (r k : ℂ) ^ ((n : ℂ) ^ 2 / 2) := by rw [h₉]
      _ = (a * Complex.exp (2 * Complex.I * m * k)) ^ n *
          (r k : ℂ) ^ ((n : ℂ) ^ 2 / 2) / Upstream.finiteQPoch (r k) (r k) n := by ring
  rw [h₈]

  -- Step 6: Apply the theta-series identity
  -- ∑ z^n * q^(n²/2) / (q;q)_n = (-z*√q; q)_∞
  -- with z = a * exp(2imk) and q = r k = exp(-2k²)
  -- Need ‖q‖ < 1, which holds since k ≠ 0
  have h₉ : ‖r k‖ < 1 := by
    have h₁₀ : 0 < k ^ 2 := by positivity
    rw [r, Complex.norm_exp, Real.exp_lt_one_iff]
    have : (-2 * (k : Complex) ^ 2) = ((-2 * k ^ 2 : Real) : Complex) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    linarith
  have h₁₀ : (∑' n : ℕ, (a * Complex.exp (2 * Complex.I * m * k)) ^ n *
      (r k : ℂ) ^ ((n : ℂ) ^ 2 / 2) / Upstream.finiteQPoch (r k) (r k) n) =
      thetaSeries (a * Complex.exp (2 * Complex.I * m * k)) (r k) := by
    rfl
  rw [h₁₀]
  -- Apply thetaSeries_eq_qPochhammer
  have h₁₁ : thetaSeries (a * Complex.exp (2 * Complex.I * m * k)) (r k) =
      qPochhammerInfinity (-(a * Complex.exp (2 * Complex.I * m * k)) * Complex.sqrt (r k)) (r k) := by
    apply thetaSeries_eq_qPochhammer
    exact h₉
  rw [h₁₁]

  -- Step 7: Simplify -z*√q where z = a*exp(2imk) and q = r = exp(-2k²)
  -- √q = √(exp(-2k²)) = exp(-k²)
  -- -z*√q = -a*exp(2imk)*exp(-k²) = -a*exp(-k² + 2imk)
  have h₁₃ : Complex.sqrt (r k) = Complex.exp (-(k : ℂ) ^ 2) := by
    rw [r]
    -- sqrt(exp(-2k²)) = exp(-k²)
    -- Use: Complex.sqrt z = z ^ (2⁻¹)
    -- And: (exp(x))^(2⁻¹) = exp(log(exp(x)) * (2⁻¹)) = exp(x * (2⁻¹)) when x is real
    have h_exp_ne_zero : Complex.exp (-2 * (k : ℂ) ^ 2) ≠ 0 := Complex.exp_ne_zero _
    calc
      Complex.sqrt (Complex.exp (-2 * (k : ℂ) ^ 2)) =
          (Complex.exp (-2 * (k : ℂ) ^ 2)) ^ (2⁻¹ : ℂ) := by simp [Complex.sqrt]
      _ = Complex.exp (Complex.log (Complex.exp (-2 * (k : ℂ) ^ 2)) * (2⁻¹ : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero h_exp_ne_zero]
      _ = Complex.exp ((-2 * (k : ℂ) ^ 2) * (2⁻¹ : ℂ)) := by
        -- Since -2*k² is real (k is real), log(exp(-2*k²)) = -2*k²
        -- We need to show the imaginary part condition for log_exp
        -- First, show that (-2 * k^2).im = 0
        have h_k_sq_im : ((k : ℂ) ^ 2).im = 0 := by
          simp [Complex.ext_iff, pow_two, Complex.ofReal_re, Complex.ofReal_im]
          <;> ring_nf
          <;> norm_num
        have h_neg2k2_im : (-2 * (k : ℂ) ^ 2).im = 0 := by
          simp [Complex.ext_iff, Complex.im, Complex.ofReal_im, h_k_sq_im]
          <;> ring_nf
          <;> norm_num
        have h_log_exp : Complex.log (Complex.exp (-2 * (k : ℂ) ^ 2)) = -2 * (k : ℂ) ^ 2 := by
          apply Complex.log_exp
          · -- Show -π < 0
            rw [h_neg2k2_im]
            linarith [Real.pi_pos]
          · -- Show 0 ≤ π
            rw [h_neg2k2_im]
            linarith [Real.pi_pos]
        rw [h_log_exp]
      _ = Complex.exp (-(k : ℂ) ^ 2) := by
        -- Simplify: -2 * k² * (2⁻¹) = -k²
        have : (-2 * (k : ℂ) ^ 2) * (2⁻¹ : ℂ) = -(k : ℂ) ^ 2 := by ring_nf
        rw [this]
  rw [h₁₃]
  -- Simplify: -(a * exp(2imk)) * exp(-k²) = -a * exp(-k² + 2imk)
  have h₁₇ : (-(a * Complex.exp (2 * Complex.I * m * k)) * Complex.exp (-(k : ℂ) ^ 2) : ℂ) =
      -a * Complex.exp (-(k : ℂ) ^ 2 + 2 * Complex.I * m * k) := by
    calc
      (-(a * Complex.exp (2 * Complex.I * m * k)) * Complex.exp (-(k : ℂ) ^ 2) : ℂ) =
          -a * Complex.exp (2 * Complex.I * m * k) * Complex.exp (-(k : ℂ) ^ 2) := by ring
      _ = -a * (Complex.exp (2 * Complex.I * m * k) * Complex.exp (-(k : ℂ) ^ 2)) := by ring
      _ = -a * Complex.exp (-(k : ℂ) ^ 2 + 2 * Complex.I * m * k) := by
        rw [← Complex.exp_add]
        <;> ring_nf
  rw [h₁₇]
  -- Simplify r k to exp(-2k²)
  simp [r]

/-! ## Main theorem -/

/-- Entry 16.1.3: reciprocal-product Gaussian integral. -/
theorem entry_16_1_3
    (a : ℂ) (m k : ℝ)
    (hk : k ≠ 0)
    (ha : ‖a‖ < 1) :
    literalStatement a m k := by
  intro hk' ha'
  -- literalStatement: ∫ exp(-x^2 + 2mx) / (a*exp(2ikx);r)_∞ = √π * exp(m^2) * (-a*exp(-k^2+2imk);r)_∞
  -- Proof strategy:
  -- 1. Use reciprocal_euler_pointwise to expand the integrand as a series
  -- 2. Apply integral_tsum_eq_tsum_integral to interchange sum and integral
  -- 3. Use tsum_integral_eq_rhs to sum the series to the RHS
  -- The k ≠ 0 hypothesis is now in the statement, so the nome r = exp(-2k²)
  -- satisfies ‖r‖ < 1 and the q-product converges.
  -- See ChatGPT Pro Q8027 for the k ≠ 0 route.
  calc
    (∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) /
        qPochhammerInfinity (a * Complex.exp (2 * Complex.I * k * x))
          (Complex.exp (-2 * (k : ℂ) ^ 2))) =
        ∫ x : ℝ, (∑' n : ℕ, F a m k n x) ∂volume := by
      -- Use reciprocal_euler_pointwise to expand the integrand
      congr 1
      ext x
      rw [reciprocal_euler_pointwise a m k ha hk x]
    _ = ∑' n : ℕ, ∫ x : ℝ, F a m k n x ∂volume := by
      -- Interchange sum and integral using dominated convergence
      rw [integral_tsum_eq_tsum_integral a m k ha]
    _ = Real.sqrt Real.pi * Complex.exp (m ^ 2) *
        qPochhammerInfinity
          (-a * Complex.exp (-(k : ℂ) ^ 2 + 2 * Complex.I * m * k))
          (Complex.exp (-2 * (k : ℂ) ^ 2)) := by
      -- Sum the series to get the RHS
      rw [tsum_integral_eq_rhs a m k ha hk]

end RNotes.PartI.Chapter16.Entry_16_1_3_Proof


