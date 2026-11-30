-- Prove2me | solution 1 for Hadamard.entire_no_zeros_is_exp_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:34:23.426796+00:00
-- url     : https://prove2.me/submissions/b36ee38b-32aa-4621-8b54-0a4099d8ef33

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Theorems.hex_11.hex_8d.Thm_Hadamard_norm_le_maxModulus_on_circle
import Theorems.hex_ea.hex_c3.Thm_Hadamard_maxModulus_le_of_forall_norm_le
import Theorems.hex_49.hex_be.Thm_Hadamard_maxModulus_mono_of_differentiable
import Theorems.hex_ce.hex_fc.Thm_Hadamard_re_le_of_norm_exp_le
import Theorems.hex_77.hex_93.Thm_Hadamard_maxModulus_subseq_bound_of_order
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_47.hex_d7.Thm_Hadamard_polynomial_from_growth
import Theorems.hex_c5.hex_98.Thm_EntireLog_entire_has_entire_log_of_no_zeros

attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (f : ℂ → ℂ) (ρ : ℝ)
    (h_finite_order : hasFiniteOrder f)
    (h_order : order f = ρ)
    (h_no_zeros : ∀ z : ℂ, f z ≠ 0) :
  ∃ g : Polynomial ℂ, (∀ z, f z = exp (g.eval z)) ∧ (g.natDegree : ℝ) ≤ ρ := by
  classical
 -- Proof strategy:
  --
  -- Step 1: Since f has no zeros and is entire, construct g = log f
  -- Step 2: Show g is entire (continuous branch of logarithm exists)
  -- Step 3: From finite order of f, derive growth bound on Re g
  -- Step 4: Apply polynomial_from_growth to conclude g is polynomial
  --
  -- The key insight: |f(z)| = e^{Re g(z)}, so
  --   |f(z)| < exp(|z|^ρ) ⟹ Re g(z) < |z|^ρ
  -- Extract the finite order data
  obtain ⟨hf_diff, ρ₀, R₀, hf_bound⟩ := h_finite_order
  -- Auxiliary function used in `order`,
  -- so we can reuse the boundedness coming from `hasFiniteOrder`.
  let u : ℝ → ℝ := fun r : ℝ =>
    if r > 0 ∧ maxModulus f r > 1 then
      Real.log (Real.log (maxModulus f r)) / Real.log r
    else 0
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop u := by
    refine isBoundedUnder_of_eventually_le (f := atTop) (u := u) (a := max ρ₀ 0) ?_
    refine (eventually_atTop.2 ⟨max R₀ 2, ?_⟩)
    intro r hr
    have hr_ge_R0 : R₀ ≤ r := le_trans (le_max_left _ _) hr
    have hr_ge2 : (2 : ℝ) ≤ r := le_trans (le_max_right _ _) hr
    have hr_pos : 0 < r := by linarith [hr_ge2]
    have hr_gt1 : 1 < r := by linarith [hr_ge2]
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
    by_cases hM : maxModulus f r > 1
    · have hM_le : maxModulus f r ≤ Real.exp (r ^ ρ₀) := by
        refine maxModulus_le_of_forall_norm_le f hf_diff.continuous (le_of_lt hr_pos) ?_
        intro z hz
        have hRz : R₀ ≤ ‖z‖ := by simpa [hz] using hr_ge_R0
        have : ‖f z‖ < Real.exp (r ^ ρ₀) := by simpa [hz] using hf_bound z hRz
        exact le_of_lt this
      have hlogM_le : Real.log (maxModulus f r) ≤ r ^ ρ₀ := by
        have hM_pos : 0 < maxModulus f r := lt_trans (by linarith) hM
        have := Real.log_le_log hM_pos hM_le
        simpa [Real.log_exp] using this
      have hlogM_pos : 0 < Real.log (maxModulus f r) := Real.log_pos hM
      have hloglog_le : Real.log (Real.log (maxModulus f r)) ≤ Real.log (r ^ ρ₀) :=
        Real.log_le_log hlogM_pos hlogM_le
      have hratio_le : Real.log (Real.log (maxModulus f r)) / Real.log r ≤ ρ₀ := by
        have hlogr : Real.log (r ^ ρ₀) = ρ₀ * Real.log r := Real.log_rpow hr_pos ρ₀
        have : Real.log (Real.log (maxModulus f r)) ≤ ρ₀ * Real.log r := by
          rw [← hlogr]
          exact hloglog_le
        exact (div_le_iff₀ hlogr_pos).2 this
      have hcond : r > 0 ∧ maxModulus f r > 1 := ⟨hr_pos, hM⟩
      have : u r ≤ ρ₀ := by simpa [u, hcond] using hratio_le
      exact le_trans this (le_max_left _ _)
    · have hcond : ¬ (r > 0 ∧ maxModulus f r > 1) := by
        intro hcond; exact hM hcond.2
      simp [u, hcond, le_max_right _ _]
  have hρ : 0 ≤ ρ := by
    have horder_nonneg : 0 ≤ order f := by
      by_cases hex : ∃ r0 : ℝ, maxModulus f r0 > 1
      · rcases hex with ⟨r0, hr0⟩
        let c : ℝ := Real.log (Real.log (maxModulus f r0))
        let v : ℝ → ℝ := fun r : ℝ => c / Real.log r
        have hv : v ≤ᶠ[atTop] u := by
          refine (eventually_atTop.2 ⟨max r0 2, ?_⟩)
          intro r hr
          have hr_ge_r0 : r0 ≤ r := le_trans (le_max_left _ _) hr
          have hr_ge2 : (2 : ℝ) ≤ r := le_trans (le_max_right _ _) hr
          have hr_pos : 0 < r := by linarith [hr_ge2]
          have hr_gt1 : 1 < r := by linarith [hr_ge2]
          have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
          have hr0_nonneg : 0 ≤ r0 := by
            by_contra hneg
            have hset_empty : {y : ℝ | ∃ z : ℂ, ‖z‖ = r0 ∧ y = ‖f z‖} = ∅ := by
              ext y
              constructor
              · rintro ⟨z, hz, rfl⟩
                have : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
                linarith [hneg, hz]
              · intro hy; cases hy
            have : maxModulus f r0 = 0 := by
              simp [maxModulus, hset_empty]
            linarith [hr0, this]
          have hmono : maxModulus f r0 ≤ maxModulus f r :=
            maxModulus_mono_of_differentiable f hf_diff hr_pos hr0_nonneg hr_ge_r0
          have hM_r : maxModulus f r > 1 := lt_of_lt_of_le hr0 hmono
          have hloglog_mono : c ≤ Real.log (Real.log (maxModulus f r)) := by
            have hM0_pos : 0 < maxModulus f r0 := lt_trans (by linarith) hr0
            have hlogM0_pos : 0 < Real.log (maxModulus f r0) := Real.log_pos hr0
            have hlogM_mono : Real.log (maxModulus f r0) ≤ Real.log (maxModulus f r) :=
              Real.log_le_log hM0_pos hmono
            have : Real.log (Real.log (maxModulus f r0)) ≤ Real.log (Real.log (maxModulus f r)) :=
              Real.log_le_log hlogM0_pos hlogM_mono
            simpa [c] using this
          have hdiv :
              c / Real.log r ≤ Real.log (Real.log (maxModulus f r)) / Real.log r :=
            div_le_div_of_nonneg_right hloglog_mono (le_of_lt hlogr_pos)
          have hcond : r > 0 ∧ maxModulus f r > 1 := ⟨hr_pos, hM_r⟩
          simpa [v, u, hcond] using hdiv
        have hv_tendsto : Tendsto v atTop (𝓝 (0 : ℝ)) :=
          Tendsto.div_atTop (a := c) (by simp) tendsto_log_atTop
        have hlimsup_v : Filter.limsup v atTop = (0 : ℝ) := hv_tendsto.limsup_eq
        have hv_cob : IsCoboundedUnder (· ≤ ·) atTop v := by
          have hx : ∀ᶠ r : ℝ in atTop, min 0 (c / Real.log 2) ≤ v r := by
            refine (eventually_atTop.2 ⟨2, ?_⟩)
            intro r hr
            have hr_gt1 : 1 < r := by linarith
            have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
            have hlog2_pos : 0 < Real.log 2 := by
              simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2))
            by_cases hc : 0 ≤ c
            · have hv_nonneg : 0 ≤ v r := by
                have hv' : 0 ≤ c / Real.log r := div_nonneg hc (le_of_lt hlogr_pos)
                simpa [v] using hv'
              have hmin_eq : min 0 (c / Real.log 2) = 0 := by
                have hdiv_nonneg : 0 ≤ c / Real.log 2 := div_nonneg hc (le_of_lt hlog2_pos)
                simp [min_eq_left hdiv_nonneg]
              rw [hmin_eq]
              exact hv_nonneg
            · have hc' : c < 0 := lt_of_not_ge hc
              have hlog2_le : Real.log 2 ≤ Real.log r := by
                have : (2 : ℝ) ≤ r := hr
                exact Real.log_le_log (by positivity) this
              have hmin : min 0 (c / Real.log 2) = c / Real.log 2 := by
                have : c / Real.log 2 ≤ 0 := by
                  exact div_nonpos_of_nonpos_of_nonneg (le_of_lt hc') (le_of_lt hlog2_pos)
                simp [min_eq_right this]
              have hinv : (Real.log r)⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hlog2_pos hlog2_le
              have hdiv : c / Real.log 2 ≤ c / Real.log r := by
                have hmul : c * (Real.log 2)⁻¹ ≤ c * (Real.log r)⁻¹ :=
                  mul_le_mul_of_nonpos_left hinv (le_of_lt hc')
                simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
              have : min 0 (c / Real.log 2) ≤ v r := by
                -- `c/log2 ≤ c/logr`
                simpa [v, hmin] using hdiv
              exact this
          exact isCoboundedUnder_le_of_eventually_le atTop hx
        have hlim : Filter.limsup v atTop ≤ Filter.limsup u atTop :=
          limsup_le_limsup hv (hu := hv_cob) (hv := by simpa [u] using hu_bdd)
        have : (0 : ℝ) ≤ Filter.limsup u atTop := by
          simpa [hlimsup_v] using hlim
        simpa [order, u] using this
      · have hM_all : ∀ r : ℝ, maxModulus f r ≤ 1 := by
          intro r
          by_contra h
          exact hex ⟨r, lt_of_not_ge h⟩
        have hcond : ∀ r : ℝ, ¬(r > 0 ∧ maxModulus f r > 1) := by
          intro r
          rintro ⟨_, hM⟩
          exact (not_lt_of_ge (hM_all r)) hM
        have : order f = 0 := by
          simp [order, hcond]
        rw [this]
    rw [← h_order]
    exact horder_nonneg
  -- Step 1 & 2: Construct entire logarithm g
  -- Since f never vanishes, Complex.log is well-defined on its image
  -- and we can construct an entire branch of log
  -- (This requires careful handling of branch cuts - ax_iomatize for now)
  -- Existence of an entire logarithm: f = exp ∘ g with g entire.
  -- This is a standard covering-space/analytic-continuation result.
  have h_log_exists : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = exp (g z) :=
    EntireLog.entire_has_entire_log_of_no_zeros f hf_diff h_no_zeros
  obtain ⟨g, hg_diff, hg_formula⟩ := h_log_exists
  -- Step 3: Derive growth bound on Re g from order of f
  -- Key: order f = ρ means for any ε > 0, |f(z)| < exp(|z|^(ρ+ε)) for large |z|
  have h_growth : ∀ ε > 0, ∃ r_seq : ℕ → ℝ,
      Filter.Tendsto r_seq Filter.atTop Filter.atTop ∧
      ∀ n : ℕ, ∀ z : ℂ, ‖z‖ = r_seq n → (g z).re < ‖z‖^(ρ + ε) := by
    intro ε hε
    -- Build a subsequence of radii from the limsup definition of `order f = ρ` where
    -- the maximal modulus is bounded by `exp(r^(ρ+ε/2))`.
    have h_order_rseq : ∃ r0 : ℕ → ℝ,
        Filter.Tendsto r0 atTop atTop ∧
        (∀ n, 0 < r0 n) ∧
        ∀ n, maxModulus f (r0 n) ≤ Real.exp ((r0 n) ^ (ρ + ε / 2)) := by
      rcases maxModulus_subseq_bound_of_order f ρ (ε/2) (by linarith) h_order
          (by simpa [u] using hu_bdd) with ⟨r0, ht, hpos, hbd⟩
      refine ⟨r0, ht, hpos, ?_⟩
      intro n; simpa [add_comm, add_left_comm, add_assoc, div_eq_mul_inv, two_mul] using hbd n
    rcases h_order_rseq with ⟨r0, hr0_tendsto, hr0_pos, hM_bound⟩
    -- Shift to ensure all radii are ≥ 2 (so we can use strict monotonicity in the exponent)
    have : ∀ᶠ n in atTop, (2 : ℝ) ≤ r0 n :=
      (hr0_tendsto.eventually_ge_atTop 2)
    rcases (eventually_atTop.1 this) with ⟨N, hN⟩
    -- Define the working sequence
    let r_seq : ℕ → ℝ := fun n => r0 (n + N)
    have hrseq_tendsto : Filter.Tendsto r_seq atTop atTop :=
      hr0_tendsto.comp (tendsto_add_atTop_nat N)
    refine ⟨r_seq, hrseq_tendsto, ?_⟩
    intro n z hz
    have hz_r : ‖z‖ = r0 (n + N) := hz
    -- Bound pointwise by the maximal modulus on the circle
    have hpt_le : ‖f z‖ ≤ maxModulus f (r0 (n + N)) :=
      norm_le_maxModulus_on_circle f hf_diff.continuous hz_r
    have hM : maxModulus f (r0 (n + N)) ≤ Real.exp ((r0 (n + N)) ^ (ρ + ε / 2)) :=
      hM_bound (n + N)
    have hnorm_le : ‖f z‖ ≤ Real.exp (‖z‖ ^ (ρ + ε / 2)) := by simpa [hz_r] using le_trans hpt_le hM
    -- Convert to Re g bound via f = exp g
    have : ‖f z‖ = Real.exp (g z).re := by
      rw [hg_formula z, Complex.norm_exp]
    -- Strict inequality, using monotonicity of exp
    have hRe : (g z).re ≤ ‖z‖ ^ (ρ + ε / 2) :=
      re_le_of_norm_exp_le (by
        rw [← hg_formula z]
        exact hnorm_le)
    -- Strengthen exponent from `ρ + ε/2` to `ρ + ε` using `‖z‖ > 1` (true by construction).
    have hr_ge2 : (2 : ℝ) ≤ ‖z‖ := by
      have : (2 : ℝ) ≤ r0 (n + N) := hN (n + N) (Nat.le_add_left N n)
      simpa [hz_r]
    have hr_gt1 : 1 < ‖z‖ := by linarith [hr_ge2]
    have hrpow_lt : ‖z‖ ^ (ρ + ε / 2) < ‖z‖ ^ (ρ + ε) :=
      Real.rpow_lt_rpow_of_exponent_lt hr_gt1 (by linarith)
    exact lt_of_le_of_lt hRe hrpow_lt
  -- Step 4: Apply polynomial_from_growth
  obtain ⟨p, hp_formula, hp_degree⟩ := polynomial_from_growth g ρ hρ hg_diff h_growth
  -- Conclude
  use p
  constructor
  · intro z
    rw [← hp_formula z]
    exact hg_formula z
  · exact hp_degree
end Hadamard
