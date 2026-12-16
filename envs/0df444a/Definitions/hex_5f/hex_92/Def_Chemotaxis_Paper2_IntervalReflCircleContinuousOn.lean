-- Prove2me | Definitions.hex_5f.hex_92.Def_Chemotaxis_Paper2_IntervalReflCircleContinuousOn
-- name    : Chemotaxis_Paper2_IntervalReflCircleContinuousOn
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:05:59.746571+00:00
-- url     : https://prove2.me/theorems/5f929e6f-db28-50f3-bcbf-b1d6bad87bb4
-- title:
--   Fourier coefficients of the even reflection of continuous interval data
-- statement:
--   Let $f$ be real valued and continuous on $[0,1]$. Viewed as complex valued, it is integrable on this interval. Let $F$ be its even reflection on the circle of period two. For every $n\in\mathbb Z$, the complex Fourier coefficient of $F$ is the real cosine integral viewed as a complex number
--   $$
--   \widehat F(n)=\int_0^1 f(x)\cos(n\pi x)\,dx.
--   $$
--   In particular, $\widehat F(-n)=\widehat F(n)$, and $\widehat F(n)$ equals its real part viewed as a complex number. For $n\in\mathbb N_0$, the interval cosine coefficient is $\operatorname{Re}\widehat F(0)$ in mode zero and $2\operatorname{Re}\widehat F(n)$ in every positive mode. If the cosine coefficients are absolutely summable, then so are the Fourier coefficients of $F$ over $\mathbb Z$.
--
--   These identities transfer absolute summability from the interval cosine expansion to the circle Fourier expansion using only continuity on $[0,1]$, with no continuity requirement on a real-line extension.
-- source:
--   Chemotaxis/Paper2/IntervalReflCircleContinuousOn.lean, lines 41-139, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_db.hex_bf.Def_Chemotaxis_PDE_Interval_IntervalCosineInversion
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open MeasureTheory Complex
open Chemotaxis.CosineParsevalTransfer
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalCosineInversion
open scoped Real
namespace Chemotaxis.Paper2.IntervalReflCircleContinuousOn
noncomputable section
local notation "fco" => fourierCoeffOn (show (-1 : ℝ) < 1 by norm_num)
/-- `ContinuousOn f [0,1]` gives the interval-integrability the cosine coefficients use. -/
theorem ofReal_intervalIntegrable_of_continuousOn
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    IntervalIntegrable (fun x => (f x : ℂ)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact Complex.continuous_ofReal.comp_continuousOn hf
/-- `fco (reflC f) n = ∫₀¹ cos(nπx) f(x) dx` from `ContinuousOn f [0,1]`. -/
theorem fco_eq_raw_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (n : ℤ) :
    fco (reflC f) n =
      ∫ x in (0 : ℝ)..1, (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * (f x : ℂ) :=
  unitIntervalEvenReflection_fourierCoeffOn_eq_cosineCoeff
    (ofReal_intervalIntegrable_of_continuousOn hf) n
/-- The cosine integral is real-valued (cast form). -/
theorem fco_eq_ofReal_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (n : ℤ) :
    fco (reflC f) n =
      ((∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * f x : ℝ) : ℂ) := by
  rw [fco_eq_raw_continuousOn hf n, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x _hx; push_cast; ring
/-- `cosineCoeffs f n` as the real part of the circle coefficient. -/
theorem cosineCoeffs_eq_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (n : ℕ) :
    cosineCoeffs f n =
      (if n = 0 then (1 : ℝ) else 2) * (fco (reflC f) (n : ℤ)).re := by
  rw [cosineCoeffs, unitIntervalNeumannCosineCoeff]
  have hre : (fco (reflC f) (n : ℤ)).re =
      (unitIntervalCosineRawCoeff (fun x => (f x : ℂ)) n).re := by
    rw [fco_eq_raw_continuousOn hf, unitIntervalCosineRawCoeff]; norm_cast
  rcases eq_or_ne n 0 with h | h
  · subst h; rw [hre]; simp
  · simp only [if_neg h]; rw [hre]
/-- Evenness of the circle coefficient in the frequency, `ContinuousOn` form. -/
theorem fco_neg_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (n : ℤ) : fco (reflC f) (-n) = fco (reflC f) n := by
  rw [fco_eq_raw_continuousOn hf, fco_eq_raw_continuousOn hf]
  apply intervalIntegral.integral_congr
  intro x _hx
  have hcos : ((-n : ℤ) : ℝ) * Real.pi * x = -((n : ℝ) * Real.pi * x) := by
    push_cast; ring
  simp only []; rw [hcos, Real.cos_neg]
/-- Realness of the Fourier coefficient, `ContinuousOn` form. -/
theorem fourierCoeff_ofReal_re_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (n : ℤ) :
    (((fourierCoeff (reflCircle f) n).re : ℝ) : ℂ) = fourierCoeff (reflCircle f) n := by
  rw [fourierCoeff_reflCircle, fco_eq_ofReal_continuousOn hf]; simp
/-- **`hu_sum`/`hwfac_sum` from a SATISFIABLE hypothesis.**  ℓ¹-summability of the
`reflCircle` Fourier coefficients follows from `ContinuousOn f [0,1]` (genuine for
the conj-mild slice) plus absolute summability of the cosine coefficients — no
continuity of the discontinuous lift is required. -/
theorem fourierCoeff_reflCircle_summable_of_cosineCoeff_abs_continuousOn
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hcos : Summable (fun n : ℕ => |cosineCoeffs f n|)) :
    Summable (fun n : ℤ => fourierCoeff (reflCircle f) n) := by
  classical
  have hbnd : ∀ n : ℕ,
      ‖fourierCoeff (reflCircle f) (n : ℤ)‖ ≤ |cosineCoeffs f n| := by
    intro n
    have hre : ‖fourierCoeff (reflCircle f) (n : ℤ)‖
        = |(fourierCoeff (reflCircle f) (n : ℤ)).re| := by
      rw [← fourierCoeff_ofReal_re_continuousOn hf (n : ℤ), Complex.norm_real,
        Real.norm_eq_abs, Complex.ofReal_re]
    have hcoeff : cosineCoeffs f n
        = (if n = 0 then (1 : ℝ) else 2)
            * (fourierCoeff (reflCircle f) (n : ℤ)).re := by
      rw [cosineCoeffs_eq_continuousOn hf n, fourierCoeff_reflCircle]
    rw [hre, hcoeff, abs_mul]
    have hfac : (1 : ℝ) ≤ |(if n = 0 then (1 : ℝ) else 2)| := by
      rcases eq_or_ne n 0 with h | h <;> simp [h]
    nlinarith [hfac, abs_nonneg ((fourierCoeff (reflCircle f) (n : ℤ)).re)]
  have heven : ∀ n : ℤ,
      fourierCoeff (reflCircle f) (-n) = fourierCoeff (reflCircle f) n := by
    intro n
    rw [fourierCoeff_reflCircle, fourierCoeff_reflCircle, fco_neg_continuousOn hf]
  rw [← summable_norm_iff]
  apply Summable.of_nat_of_neg_add_one
  · exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbnd hcos
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => ?_) (hcos.comp_injective (add_left_injective 1))
    rw [show (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, heven]
    simpa using hbnd (n + 1)
end
end Chemotaxis.Paper2.IntervalReflCircleContinuousOn
end


