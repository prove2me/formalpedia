-- Prove2me | Definitions.hex_b2.hex_d4.Def_Chemotaxis_PDE_Interval_IntervalCosineCoeffDecay
-- name    : Chemotaxis_PDE_Interval_IntervalCosineCoeffDecay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:46.204543+00:00
-- url     : https://prove2.me/theorems/b2d46626-fee5-5258-b066-9c43baa45794
-- title:
--   Cosine coefficient decay under homogeneous Neumann conditions
-- statement:
--   Let $f$ be real valued on $\mathbb R$ and $C^2$ on the closed interval $[0,1]$. There exists $M\ge0$, chosen independently of the frequency, such that for every $n\in\mathbb N$ the auxiliary bound holds
--   $$
--   \left|\int_0^1 \cos(n\pi x)f''(x)\,dx\right|\le M.
--   $$
--   Assume in addition that the ordinary endpoint derivatives satisfy $f'(0)=f'(1)=0$ and that the interior one-sided limits of $f'$ at $0$ and $1$ both vanish. With the uniform bound $M$ for the second-derivative coefficients, every integer $n\ge1$ satisfies
--   $$
--   \left|\int_0^1 \cos(n\pi x)f(x)\,dx\right|\le\frac{M}{(n\pi)^2}.
--   $$
--
--   The auxiliary estimate controls the cosine coefficients of the second derivative uniformly in frequency. Under both stated endpoint conditions, it supplies an inverse-square bound for the positive-frequency cosine integrals of $f$.
-- source:
--   Chemotaxis/PDE/Interval/IntervalCosineCoeffDecay.lean, lines 64-182, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalCosineInversion
open scoped Topology
namespace Chemotaxis.IntervalCosineCoeffDecay
noncomputable section
/-- For a closed-`Icc` `C²` function `f`, the Laplacian cosine coefficient
`∫₀¹ cos(nπx) · (deriv (deriv f)) x dx` is bounded, uniformly in `n`, by a single
constant `M ≥ 0` (namely the sup of `|deriv (deriv f)|` over the compact `[0,1]`,
through the a.e.-equal continuous closed-`Icc` second `derivWithin`; `|cos| ≤ 1`
and the interval has length `1`). -/
theorem exists_laplacianCoeff_bound
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      |∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * deriv (deriv f) x| ≤ M := by
  classical
  -- The continuous-on-`Icc` second `derivWithin`.
  set g₂ : ℝ → ℝ := derivWithin (derivWithin f (Set.Icc (0:ℝ) 1)) (Set.Icc (0:ℝ) 1)
    with hg₂
  have hg₂_cont : ContinuousOn g₂ (Set.Icc (0:ℝ) 1) := by
    have hg1 : ContDiffOn ℝ 1 (derivWithin f (Set.Icc (0:ℝ) 1)) (Set.Icc (0:ℝ) 1) :=
      hf.derivWithin uniqueDiffOn_Icc01 (by norm_num)
    exact hg1.continuousOn_derivWithin uniqueDiffOn_Icc01 (le_refl 1)
  -- A uniform bound `B ≥ 0` for `|g₂|` on the compact `[0,1]`.
  obtain ⟨B0, hB0mem⟩ :=
    (isCompact_Icc.image_of_continuousOn (hg₂_cont.abs)).bddAbove
  set B : ℝ := max B0 0 with hB
  have hBnonneg : 0 ≤ B := le_max_right _ _
  have hbound_g₂ : ∀ x ∈ Set.Icc (0:ℝ) 1, |g₂ x| ≤ B := by
    intro x hx
    exact (hB0mem ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  -- `deriv (deriv f)` agrees a.e. on `Ioc 0 1` with `g₂`.
  have hae : (deriv (deriv f)) =ᵐ[volume.restrict (Set.Ioc (0:ℝ) 1)] g₂ := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
    refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    push Not at hx
    obtain ⟨hxIoc, hne⟩ := hx
    simp only [Set.mem_singleton_iff]
    by_contra hx1
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hx1⟩
    -- on the interior `deriv (deriv f) x = g₂ x`.
    have heq1 : derivWithin f (Set.Icc (0 : ℝ) 1) =ᶠ[𝓝 x] deriv f := by
      filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
      exact (deriv_eq_derivWithin_interior hy).symm
    have h2 : g₂ x = deriv (deriv f) x := by
      rw [hg₂, deriv_eq_derivWithin_interior hxIoo |>.symm]
      exact Filter.EventuallyEq.deriv_eq heq1
    exact hne h2.symm
  refine ⟨B, hBnonneg, ?_⟩
  intro n
  -- Replace `deriv (deriv f)` by `g₂` in the integral (a.e. equal on `Ioc 0 1`).
  have hrw : (∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * deriv (deriv f) x)
      = ∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * g₂ x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  rw [hrw]
  -- Bound `|∫ cos · g₂| ≤ B` by `norm_integral_le_of_norm_le_const`.
  have hbnd : ∀ x ∈ Set.uIoc (0:ℝ) 1,
      ‖Real.cos ((n : ℝ) * Real.pi * x) * g₂ x‖ ≤ B := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    have hxIcc : x ∈ Set.Icc (0:ℝ) 1 := Set.Ioc_subset_Icc_self hx
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.cos ((n : ℝ) * Real.pi * x)| * |g₂ x|
        ≤ 1 * B := by
          apply mul_le_mul (Real.abs_cos_le_one _) (hbound_g₂ x hxIcc) (abs_nonneg _)
            (by norm_num)
      _ = B := one_mul B
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
  rw [Real.norm_eq_abs] at hle
  simpa using hle
/-- **C²-Neumann cosine-coefficient decay (sub-step b1).**

For `f : ℝ → ℝ` that is `C²` on `[0,1]` (closed-`Icc`), with genuine endpoint
Neumann values `deriv f 0 = deriv f 1 = 0` and vanishing one-sided endpoint limits
of `deriv f`, the cosine coefficient obeys, for `n ≥ 1`,

  `|∫₀¹ cos(nπx) · f(x) dx| ≤ M / (nπ)²`,

where `M` is the uniform Laplacian-coefficient bound from
`exists_laplacianCoeff_bound`.  This is the engine of the absolute-summability of
the cosine series. -/
theorem cosineCoeff_decay
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1))
    (htend0 : Filter.Tendsto (deriv f) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (htend1 : Filter.Tendsto (deriv f) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    (hbc0 : deriv f 0 = 0) (hbc1 : deriv f 1 = 0)
    {M : ℝ} (hMnonneg : 0 ≤ M)
    (hMbound : ∀ n : ℕ,
      |∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * deriv (deriv f) x| ≤ M)
    {n : ℕ} (hn : 1 ≤ n) :
    |∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * f x| ≤
      M / ((n : ℝ) * Real.pi) ^ 2 := by
  have _ := hMnonneg
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnpi_pos : (0 : ℝ) < (n : ℝ) * Real.pi := mul_pos hnpos Real.pi_pos
  have hnpi_sq_pos : (0 : ℝ) < ((n : ℝ) * Real.pi) ^ 2 := by positivity
  -- the eigenfunction IBP identity.
  have hIBP := intervalCosineLaplacianCoeff_eq_of_contDiffOn n hf htend0 htend1 hbc0 hbc1
  -- so `∫ cos f = -(1/(nπ)²) · ∫ cos f''`.
  have hsolve : (∫ x in (0:ℝ)..1, Real.cos ((n:ℝ) * Real.pi * x) * f x)
      = -(1 / ((n:ℝ) * Real.pi) ^ 2) *
          (∫ x in (0:ℝ)..1, Real.cos ((n:ℝ) * Real.pi * x) * deriv (deriv f) x) := by
    -- from `hIBP : ∫cos f'' = -(nπ)² ∫cos f`.
    field_simp
    rw [hIBP]; ring
  rw [hsolve, abs_mul]
  have habs1 : |(-(1 / ((n:ℝ) * Real.pi) ^ 2))| = 1 / ((n:ℝ) * Real.pi) ^ 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  rw [habs1]
  calc 1 / ((n:ℝ) * Real.pi) ^ 2 *
        |∫ x in (0:ℝ)..1, Real.cos ((n:ℝ) * Real.pi * x) * deriv (deriv f) x|
      ≤ 1 / ((n:ℝ) * Real.pi) ^ 2 * M := by
        apply mul_le_mul_of_nonneg_left (hMbound n) (by positivity)
    _ = M / ((n:ℝ) * Real.pi) ^ 2 := by ring
end
end Chemotaxis.IntervalCosineCoeffDecay
end


