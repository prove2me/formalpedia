-- Prove2me | Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
-- name    : EulerChunk3641_003
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T02:43:19.610433+00:00
-- url     : https://prove2.me/theorems/4e20038d-f851-5493-ba1d-1a8a701bd2d3
-- title:
--   Euler blowup chunk 3 (#3641)
-- statement:
--   Chunk 3 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

noncomputable section
noncomputable section
open Set MeasureTheory
namespace EulerPacketRay

open Set Filter Real EulerPacketGrowth EulerPacketPerturbation
open scoped Topology

/-- The sum norm of three scalar coordinates. -/
def norm3 (p q n : ℝ) : ℝ := |p| + |q| + |n|

/-- Exact Duhamel formulas for the triangular ray system. -/
theorem triangular_ray_formula
    {β T : ℝ} {P Q N f g h : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P (-Q t + f t) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q (-2 * β * N t + g t) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivAt N (h t) t)
    (hfc : ContinuousOn f (Icc 0 T)) (hgc : ContinuousOn g (Icc 0 T))
    (hhc : ContinuousOn h (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      P t = P 0 - t * Q 0 + β * t ^ 2 * N 0 +
        ∫ s in (0 : ℝ)..t, f s - (t - s) * g s + β * (t - s) ^ 2 * h s ∧
      Q t = Q 0 - 2 * β * t * N 0 +
        ∫ s in (0 : ℝ)..t, g s - 2 * β * (t - s) * h s ∧
      N t = N 0 + ∫ s in (0 : ℝ)..t, h s := by
  intro t ht
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have htc : ContinuousOn (fun s : ℝ => t - s) (Icc 0 T) := by fun_prop
  have hPc : ContinuousOn (fun s => f s - (t - s) * g s + β * (t - s) ^ 2 * h s) (Icc 0 T) :=
    (hfc.sub (htc.mul hgc)).add ((continuousOn_const.mul (htc.pow 2)).mul hhc)
  have hQc : ContinuousOn (fun s => g s - 2 * β * (t - s) * h s) (Icc 0 T) :=
    hgc.sub ((continuousOn_const.mul htc).mul hhc)
  have hPi : IntervalIntegrable (fun s => f s - (t - s) * g s + β * (t - s) ^ 2 * h s)
      MeasureTheory.volume 0 t := (hPc.mono hsub).intervalIntegrable
  have hQi : IntervalIntegrable (fun s => g s - 2 * β * (t - s) * h s)
      MeasureTheory.volume 0 t := (hQc.mono hsub).intervalIntegrable
  have hNi : IntervalIntegrable h MeasureTheory.volume 0 t := (hhc.mono hsub).intervalIntegrable
  have hdP : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun r => P r - (t - r) * Q r + β * (t - r) ^ 2 * N r)
        (f s - (t - s) * g s + β * (t - s) ^ 2 * h s) s := by
    intro s hs
    have hsab := hsub hs
    have hd := (hasDerivAt_id s).const_sub t
    apply (((hP s hsab).sub (hd.mul (hQ s hsab))).add
      (((hd.fun_pow 2).const_mul β).mul (hN s hsab))).congr_deriv
    dsimp
    ring
  have hdQ : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun r => Q r - 2 * β * (t - r) * N r)
        (g s - 2 * β * (t - s) * h s) s := by
    intro s hs
    have hsab := hsub hs
    have hd := ((hasDerivAt_id s).const_sub t).const_mul (2 * β)
    apply ((hQ s hsab).sub (hd.mul (hN s hsab))).congr_deriv
    dsimp
    ring
  have hFP := intervalIntegral.integral_eq_sub_of_hasDerivAt hdP hPi
  have hFQ := intervalIntegral.integral_eq_sub_of_hasDerivAt hdQ hQi
  have hFN := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hN s (hsub hs)) hNi
  simp only [sub_self, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero] at hFP hFQ
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The triangular ray propagator has a polynomial norm bound. -/
theorem triangular_ray_kernel_bound
    {β Θ d p q n : ℝ}
    (hβ : 0 ≤ β) (hβupper : β ≤ 1) (hΘ : 1 ≤ Θ) (hd : 0 ≤ d) (hdΘ : d ≤ Θ) :
    norm3 (p - d * q + β * d ^ 2 * n) (q - 2 * β * d * n) n ≤
      4 * Θ ^ 2 * norm3 p q n := by
  have hΘ0 : 0 ≤ Θ := le_trans zero_le_one hΘ
  have hd2 : d ^ 2 ≤ Θ ^ 2 := (sq_le_sq₀ hd hΘ0).mpr hdΘ
  have h1 := abs_add_le (p - d * q) (β * d ^ 2 * n)
  have h2 : |p - d * q| ≤ |p| + |d * q| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le p (d * q)
  have h3 : |q - 2 * β * d * n| ≤ |q| + |2 * β * d * n| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le q (2 * β * d * n)
  simp only [abs_mul, abs_of_nonneg hβ, abs_of_nonneg hd, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (sq_nonneg d)] at h1 h2 h3
  have hcol1 : 1 ≤ 4 * Θ ^ 2 := by nlinarith
  have hcol2 : d + 1 ≤ 4 * Θ ^ 2 := by nlinarith
  have hβd2 : β * d ^ 2 ≤ Θ ^ 2 :=
    (mul_le_mul_of_nonneg_right hβupper (sq_nonneg d)).trans (by simpa using hd2)
  have hβd : β * d ≤ Θ :=
    (mul_le_mul_of_nonneg_right hβupper hd).trans (by simpa using hdΘ)
  have hcol3 : β * d ^ 2 + 2 * β * d + 1 ≤ 4 * Θ ^ 2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_right hcol1 (abs_nonneg p)
  have hq := mul_le_mul_of_nonneg_right hcol2 (abs_nonneg q)
  have hn := mul_le_mul_of_nonneg_right hcol3 (abs_nonneg n)
  unfold norm3
  nlinarith

/-- The exact triangular ray equations imply a polynomial Duhamel bound. -/
theorem triangular_ray_forced_bound
    {β Θ T : ℝ} {P Q N f g h : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβupper : β ≤ 1) (hΘ : 1 ≤ Θ) (hT : T ≤ Θ)
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P (-Q t + f t) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q (-2 * β * N t + g t) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivAt N (h t) t)
    (hfc : ContinuousOn f (Icc 0 T)) (hgc : ContinuousOn g (Icc 0 T))
    (hhc : ContinuousOn h (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, norm3 (P t) (Q t) (N t) ≤
      4 * Θ ^ 2 * norm3 (P 0) (Q 0) (N 0) +
        4 * Θ ^ 2 * ∫ s in (0 : ℝ)..t, norm3 (f s) (g s) (h s) := by
  intro t ht
  have hformula := triangular_ray_formula hP hQ hN hfc hgc hhc t ht
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have htc : ContinuousOn (fun s : ℝ => t - s) (Icc 0 T) := by fun_prop
  have hc1 : ContinuousOn (fun s => f s - (t - s) * g s + β * (t - s) ^ 2 * h s) (Icc 0 T) :=
    (hfc.sub (htc.mul hgc)).add ((continuousOn_const.mul (htc.pow 2)).mul hhc)
  have hc2 : ContinuousOn (fun s => g s - 2 * β * (t - s) * h s) (Icc 0 T) :=
    hgc.sub ((continuousOn_const.mul htc).mul hhc)
  have hi1 : IntervalIntegrable (fun s => |f s - (t - s) * g s + β * (t - s) ^ 2 * h s|)
      MeasureTheory.volume 0 t := (hc1.abs.mono hsub).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s => |g s - 2 * β * (t - s) * h s|)
      MeasureTheory.volume 0 t := (hc2.abs.mono hsub).intervalIntegrable
  have hi3 : IntervalIntegrable (fun s => |h s|) MeasureTheory.volume 0 t :=
    (hhc.abs.mono hsub).intervalIntegrable
  have himajor : IntervalIntegrable (fun s => (4 * Θ ^ 2) * norm3 (f s) (g s) (h s))
      MeasureTheory.volume 0 t :=
    (((hfc.abs.add hgc.abs).add hhc.abs).mono hsub).intervalIntegrable.const_mul (4 * Θ ^ 2)
  have hpoint : ∀ s ∈ Icc 0 t,
      norm3 (f s - (t - s) * g s + β * (t - s) ^ 2 * h s)
        (g s - 2 * β * (t - s) * h s) (h s) ≤ 4 * Θ ^ 2 * norm3 (f s) (g s) (h s) := by
    intro s hs
    apply triangular_ray_kernel_bound hβ hβupper hΘ
    · linarith [hs.2]
    · linarith [hs.1, ht.2]
  have hmono := intervalIntegral.integral_mono_on ht.1 ((hi1.add hi2).add hi3) himajor hpoint
  rw [intervalIntegral.integral_const_mul] at hmono
  have hI :
      |∫ s in (0 : ℝ)..t, f s - (t - s) * g s + β * (t - s) ^ 2 * h s| +
      |∫ s in (0 : ℝ)..t, g s - 2 * β * (t - s) * h s| + |∫ s in (0 : ℝ)..t, h s| ≤
      ∫ s in (0 : ℝ)..t, norm3 (f s - (t - s) * g s + β * (t - s) ^ 2 * h s)
        (g s - 2 * β * (t - s) * h s) (h s) := by
    unfold norm3
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    exact add_le_add (add_le_add (intervalIntegral.abs_integral_le_integral_abs ht.1)
      (intervalIntegral.abs_integral_le_integral_abs ht.1)) (intervalIntegral.abs_integral_le_integral_abs ht.1)
  have hbase := triangular_ray_kernel_bound (p := P 0) (q := Q 0) (n := N 0)
    hβ hβupper hΘ ht.1 (ht.2.trans hT)
  have hPt : |P t| ≤ |P 0 - t * Q 0 + β * t ^ 2 * N 0| +
      |∫ s in (0 : ℝ)..t, f s - (t - s) * g s + β * (t - s) ^ 2 * h s| := by
    rw [hformula.1]
    exact abs_add_le _ _
  have hQt : |Q t| ≤ |Q 0 - 2 * β * t * N 0| +
      |∫ s in (0 : ℝ)..t, g s - 2 * β * (t - s) * h s| := by
    rw [hformula.2.1]
    exact abs_add_le _ _
  have hNt : |N t| ≤ |N 0| + |∫ s in (0 : ℝ)..t, h s| := by
    rw [hformula.2.2]
    exact abs_add_le _ _
  unfold norm3 at hbase hI hmono ⊢
  linarith

/-- A small perturbation of the triangular ray system remains polynomially
bounded on the whole interval. -/
theorem triangular_ray_perturbed_bound
    {β Θ T δ : ℝ} {P Q N f g h : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβupper : β ≤ 1) (hΘ : 1 ≤ Θ) (hT0 : 0 ≤ T) (hT : T ≤ Θ)
    (hδ : 0 ≤ δ) (hsmall : 4 * Θ ^ 2 * δ * T ≤ 1 / 2)
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P (-Q t + f t) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q (-2 * β * N t + g t) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivAt N (h t) t)
    (hfc : ContinuousOn f (Icc 0 T)) (hgc : ContinuousOn g (Icc 0 T))
    (hhc : ContinuousOn h (Icc 0 T))
    (hforcing : ∀ t ∈ Icc 0 T, norm3 (f t) (g t) (h t) ≤ δ * norm3 (P t) (Q t) (N t)) :
    ∀ t ∈ Icc 0 T, norm3 (P t) (Q t) (N t) ≤ 8 * Θ ^ 2 * norm3 (P 0) (Q 0) (N 0) := by
  have hPc : ContinuousOn P (Icc 0 T) := fun t ht => (hP t ht).continuousAt.continuousWithinAt
  have hQc : ContinuousOn Q (Icc 0 T) := fun t ht => (hQ t ht).continuousAt.continuousWithinAt
  have hNc : ContinuousOn N (Icc 0 T) := fun t ht => (hN t ht).continuousAt.continuousWithinAt
  have hstate : ContinuousOn (fun t => norm3 (P t) (Q t) (N t)) (Icc 0 T) :=
    (hPc.abs.add hQc.abs).add hNc.abs
  have hforce : ContinuousOn (fun t => norm3 (f t) (g t) (h t)) (Icc 0 T) :=
    (hfc.abs.add hgc.abs).add hhc.abs
  have hforced := triangular_ray_forced_bound hβ hβupper hΘ hT hP hQ hN hfc hgc hhc
  have hineq : ∀ t ∈ Icc 0 T, norm3 (P t) (Q t) (N t) ≤
      4 * Θ ^ 2 * norm3 (P 0) (Q 0) (N 0) +
        (4 * Θ ^ 2 * δ) * ∫ s in (0 : ℝ)..t, norm3 (P s) (Q s) (N s) := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hFi : IntervalIntegrable (fun s => norm3 (f s) (g s) (h s)) MeasureTheory.volume 0 t :=
      (hforce.mono hsub).intervalIntegrable
    have hSi : IntervalIntegrable (fun s => δ * norm3 (P s) (Q s) (N s)) MeasureTheory.volume 0 t :=
      ((hstate.mono hsub).intervalIntegrable).const_mul δ
    have hi := intervalIntegral.integral_mono_on ht.1 hFi hSi
      (fun s hs => hforcing s ⟨hs.1, hs.2.trans ht.2⟩)
    rw [intervalIntegral.integral_const_mul] at hi
    have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ 4 * Θ ^ 2 by positivity)
    nlinarith [hforced t ht]
  have hresult := integral_absorb
    (g := fun t => norm3 (P t) (Q t) (N t))
    (A := 4 * Θ ^ 2 * norm3 (P 0) (Q 0) (N 0)) (K := 4 * Θ ^ 2 * δ)
    hT0 hstate (fun _ _ => by unfold norm3; positivity) (by positivity)
    (by simpa using hsmall) hineq
  intro t ht
  nlinarith [hresult t ht]

/-- Ray closeness is derived from the ODE and the forcing bound, with a
polynomial loss and arbitrary small initial ray error. -/
theorem triangular_ray_difference_bound
    {β Θ T δ η : ℝ} {P Q N f g h : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβupper : β ≤ 1) (hΘ : 1 ≤ Θ) (hT0 : 0 ≤ T) (hT : T ≤ Θ)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hsmall : 4 * Θ ^ 2 * δ * T ≤ 1 / 2)
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P (-Q t + f t) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q (-2 * β * N t + g t) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivAt N (h t) t)
    (hfc : ContinuousOn f (Icc 0 T)) (hgc : ContinuousOn g (Icc 0 T))
    (hhc : ContinuousOn h (Icc 0 T))
    (hforcing : ∀ t ∈ Icc 0 T, norm3 (f t) (g t) (h t) ≤ δ * norm3 (P t) (Q t) (N t))
    (hinitial : norm3 (P 0) (Q 0) (N 0 - 1) ≤ η) :
    ∀ t ∈ Icc 0 T, norm3 (P t - β * t ^ 2) (Q t + 2 * β * t) (N t - 1) ≤
      4 * Θ ^ 2 * η + 32 * δ * Θ ^ 5 * (1 + η) := by
  have hnorm0 : norm3 (P 0) (Q 0) (N 0) ≤ 1 + η := by
    have hn : |N 0| ≤ |N 0 - 1| + 1 := by
      have := abs_add_le (N 0 - 1) 1
      simpa using this
    unfold norm3 at hinitial ⊢
    linarith
  have hstate := triangular_ray_perturbed_bound hβ hβupper hΘ hT0 hT hδ hsmall
    hP hQ hN hfc hgc hhc hforcing
  have hPe : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => P s - β * s ^ 2) (-(Q t + 2 * β * t) + f t) t := by
    intro t ht
    apply ((hP t ht).sub (((hasDerivAt_id t).fun_pow 2).const_mul β)).congr_deriv
    dsimp
    ring
  have hQe : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => Q s + 2 * β * s) (-2 * β * (N t - 1) + g t) t := by
    intro t ht
    apply ((hQ t ht).add ((hasDerivAt_id t).const_mul (2 * β))).congr_deriv
    ring
  have hNe : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => N s - 1) (h t) t :=
    fun t ht => (hN t ht).sub_const 1
  have herror := triangular_ray_forced_bound hβ hβupper hΘ hT hPe hQe hNe hfc hgc hhc
  have hforce : ContinuousOn (fun t => norm3 (f t) (g t) (h t)) (Icc 0 T) :=
    (hfc.abs.add hgc.abs).add hhc.abs
  intro t ht
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have hFi : IntervalIntegrable (fun s => norm3 (f s) (g s) (h s)) MeasureTheory.volume 0 t :=
    (hforce.mono hsub).intervalIntegrable
  have hpoint : ∀ s ∈ Icc 0 t, norm3 (f s) (g s) (h s) ≤ δ * (8 * Θ ^ 2 * (1 + η)) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hm := mul_le_mul_of_nonneg_left hnorm0 (show 0 ≤ 8 * Θ ^ 2 by positivity)
    have hbound : norm3 (P s) (Q s) (N s) ≤ 8 * Θ ^ 2 * (1 + η) := (hstate s hsT).trans hm
    exact (hforcing s hsT).trans (mul_le_mul_of_nonneg_left hbound hδ)
  have hi := intervalIntegral.integral_mono_on ht.1 hFi
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => δ * (8 * Θ ^ 2 * (1 + η)))
      MeasureTheory.volume 0 t) hpoint
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
  have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ 4 * Θ ^ 2 by positivity)
  have htΘ : t ≤ Θ := ht.2.trans hT
  have htime := mul_le_mul_of_nonneg_left htΘ (show 0 ≤ 32 * δ * Θ ^ 4 * (1 + η) by positivity)
  have hinit := mul_le_mul_of_nonneg_left hinitial (show 0 ≤ 4 * Θ ^ 2 by positivity)
  have herr := herror t ht
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, add_zero] at herr
  nlinarith

/-- Entries of the triangular ideal ray generator. -/
def idealRayEntry (β : ℝ) (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 2 then -2 * β else 0

theorem three_term_bound {a b c p q n e : ℝ}
    (ha : |a| ≤ e) (hb : |b| ≤ e) (hc : |c| ≤ e) :
    |a * p + b * q + c * n| ≤ e * norm3 p q n := by
  have h1 := abs_add_le (a * p + b * q) (c * n)
  have h2 := abs_add_le (a * p) (b * q)
  simp only [abs_mul] at h1 h2
  have hp := mul_le_mul_of_nonneg_right ha (abs_nonneg p)
  have hq := mul_le_mul_of_nonneg_right hb (abs_nonneg q)
  have hn := mul_le_mul_of_nonneg_right hc (abs_nonneg n)
  unfold norm3
  nlinarith

/-- The ray closeness estimate follows from entrywise coefficient error.
No closeness of the ray itself is assumed.  The third component stays away
from zero, as required to eliminate the third velocity coordinate. -/
theorem ray_closeness_of_coefficient_error
    {β Θ T e : ℝ} {A : ℝ → Fin 3 → Fin 3 → ℝ} {P Q N : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβupper : β ≤ 1) (hΘ : 1 ≤ Θ) (hT0 : 0 ≤ T) (hT : T ≤ Θ)
    (he : 0 ≤ e) (hsmall : 400 * e * Θ ^ 5 ≤ 1)
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P
      (A t 0 0 * P t + A t 0 1 * Q t + A t 0 2 * N t) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q
      (A t 1 0 * P t + A t 1 1 * Q t + A t 1 2 * N t) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivAt N
      (A t 2 0 * P t + A t 2 1 * Q t + A t 2 2 * N t) t)
    (hclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j - idealRayEntry β i j| ≤ e)
    (hinitial : norm3 (P 0) (Q 0) (N 0 - 1) ≤ e) :
    ∀ t ∈ Icc 0 T,
      norm3 (P t - β * t ^ 2) (Q t + 2 * β * t) (N t - 1) ≤ 200 * e * Θ ^ 5 ∧
        1 / 2 ≤ N t := by
  let f : ℝ → ℝ := fun t => A t 0 0 * P t + (A t 0 1 + 1) * Q t + A t 0 2 * N t
  let g : ℝ → ℝ := fun t => A t 1 0 * P t + A t 1 1 * Q t + (A t 1 2 + 2 * β) * N t
  let h : ℝ → ℝ := fun t => A t 2 0 * P t + A t 2 1 * Q t + A t 2 2 * N t
  have hPc : ContinuousOn P (Icc 0 T) := fun t ht => (hP t ht).continuousAt.continuousWithinAt
  have hQc : ContinuousOn Q (Icc 0 T) := fun t ht => (hQ t ht).continuousAt.continuousWithinAt
  have hNc : ContinuousOn N (Icc 0 T) := fun t ht => (hN t ht).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Icc 0 T) := by unfold f; fun_prop
  have hgc : ContinuousOn g (Icc 0 T) := by unfold g; fun_prop
  have hhc : ContinuousOn h (Icc 0 T) := by unfold h; fun_prop
  have hPf : ∀ t ∈ Icc 0 T, HasDerivAt P (-Q t + f t) t := by
    intro t ht
    apply (hP t ht).congr_deriv
    dsimp [f]
    ring
  have hQg : ∀ t ∈ Icc 0 T, HasDerivAt Q (-2 * β * N t + g t) t := by
    intro t ht
    apply (hQ t ht).congr_deriv
    dsimp [g]
    ring
  have hNh : ∀ t ∈ Icc 0 T, HasDerivAt N (h t) t := hN
  have hforcing : ∀ t ∈ Icc 0 T, norm3 (f t) (g t) (h t) ≤ (3 * e) * norm3 (P t) (Q t) (N t) := by
    intro t ht
    have hf : |f t| ≤ e * norm3 (P t) (Q t) (N t) := by
      apply three_term_bound
      · simpa [idealRayEntry] using hclose t ht 0 0
      · simpa [idealRayEntry] using hclose t ht 0 1
      · simpa [idealRayEntry] using hclose t ht 0 2
    have hg : |g t| ≤ e * norm3 (P t) (Q t) (N t) := by
      apply three_term_bound
      · simpa [idealRayEntry] using hclose t ht 1 0
      · simpa [idealRayEntry] using hclose t ht 1 1
      · simpa [idealRayEntry] using hclose t ht 1 2
    have hh : |h t| ≤ e * norm3 (P t) (Q t) (N t) := by
      apply three_term_bound
      · simpa [idealRayEntry] using hclose t ht 2 0
      · simpa [idealRayEntry] using hclose t ht 2 1
      · simpa [idealRayEntry] using hclose t ht 2 2
    unfold norm3
    unfold norm3 at hf hg hh
    nlinarith
  have hΘ0 : 0 ≤ Θ := le_trans zero_le_one hΘ
  have hpow35 : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ hΘ (by norm_num)
  have hpow25 : Θ ^ 2 ≤ Θ ^ 5 := pow_le_pow_right₀ hΘ (by norm_num)
  have hpow5 : 1 ≤ Θ ^ 5 := one_le_pow₀ hΘ
  have he1 : e ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hpow5 he
    nlinarith
  have hsm : 4 * Θ ^ 2 * (3 * e) * T ≤ 1 / 2 := by
    have ht := mul_le_mul_of_nonneg_left hT (show 0 ≤ 12 * e * Θ ^ 2 by positivity)
    have hp := mul_le_mul_of_nonneg_left hpow35 (show 0 ≤ 12 * e by positivity)
    nlinarith
  have hdiff := triangular_ray_difference_bound hβ hβupper hΘ hT0 hT
    (by positivity : 0 ≤ 3 * e) he hsm hPf hQg hNh hfc hgc hhc hforcing hinitial
  intro t ht
  have hbound : norm3 (P t - β * t ^ 2) (Q t + 2 * β * t) (N t - 1) ≤ 200 * e * Θ ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left hpow25 (show 0 ≤ 4 * e by positivity)
    have h2 := mul_le_mul_of_nonneg_left (show 1 + e ≤ 2 by linarith)
      (show 0 ≤ 96 * e * Θ ^ 5 by positivity)
    have hp : 0 ≤ e * Θ ^ 5 := by positivity
    nlinarith [hdiff t ht]
  refine ⟨hbound, ?_⟩
  have hNabs : |N t - 1| ≤ 200 * e * Θ ^ 5 := by
    unfold norm3 at hbound
    linarith [abs_nonneg (P t - β * t ^ 2), abs_nonneg (Q t + 2 * β * t)]
  have hn := (abs_le.mp hNabs).1
  nlinarith

/-- The skew matrix of the moving orthonormal frame in the source. -/
def frameSkew (B : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = 0 then (if j = 1 then B 0 1 else if j = 2 then B 0 2 else 0)
  else if i = 1 then (if j = 0 then -B 0 1 else if j = 2 then B 2 1 else 0)
  else if j = 0 then -B 0 2 else if j = 1 then -B 2 1 else 0

/-- The older gradient plus rank-one parent shear and error. -/
def parentEntry (B E : Fin 3 → Fin 3 → ℝ) (h : ℝ) (i j : Fin 3) : ℝ :=
  B i j + E i j + (if i = 1 ∧ j = 0 then h else 0)

/-- Coordinate scaling for the normalized ray. -/
def rayScale (ε : ℝ) (i : Fin 3) : ℝ := if i = 1 then ε else 1

/-- Coefficients after the moving-frame transformation and the scaling
`m/s₀=(P,εQ,N)`, `dt/dτ=ε/a`. -/
noncomputable def scaledRayEntry (a ε : ℝ) (M S : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  -(ε / a) * (rayScale ε j / rayScale ε i) * (M j i - S j i)

/-- The scaled moving-frame ray entries in normalized coefficients. -/
def normalizedRayEntry (ε H κ : ℝ) (B E : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = 0 then
    (if j = 0 then -B 0 0 - ε * E 0 0
      else if j = 1 then -H - ε * B 1 0 - ε * B 0 1 - ε ^ 2 * E 1 0
      else -B 2 0 - B 0 2 - ε * E 2 0)
  else if i = 1 then
    (if j = 0 then -E 0 1 else if j = 1 then -B 1 1 - ε * E 1 1 else -2 * κ - E 2 1)
  else if j = 0 then -ε * E 0 2
    else if j = 1 then -ε * B 1 2 + ε * B 2 1 - ε ^ 2 * E 1 2
    else -B 2 2 - ε * E 2 2

/-- Exact entries of the scaled moving-frame ray matrix. -/
theorem scaled_ray_entry_identity
    {a ε h : ℝ} {B E : Fin 3 → Fin 3 → ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    ∀ i j, scaledRayEntry a ε (parentEntry B E h) (frameSkew B) i j =
      normalizedRayEntry ε (ε ^ 2 * h / a) (B 2 1 / a)
        (fun i j => ε * B i j / a) (fun i j => E i j / a) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl] <;>
    norm_num [scaledRayEntry, parentEntry, frameSkew, rayScale, normalizedRayEntry,
      Fin.ext_iff] <;>
    field_simp <;> ring

/-- Each scaled matrix entry is close to the triangular ideal matrix when
the normalized older-gradient, error, shear, and coupling coefficients are
small. -/
theorem normalized_ray_entry_error
    {ε H κ β e : ℝ} {B E : Fin 3 → Fin 3 → ℝ}
    (hε : 0 ≤ ε) (hεupper : ε ≤ 1) (he : 0 ≤ e)
    (hB : ∀ i j, |B i j| ≤ e) (hE : ∀ i j, |E i j| ≤ e)
    (hH : |H - 1| ≤ e) (hκ : |κ - β| ≤ e) :
    ∀ i j, |normalizedRayEntry ε H κ B E i j - idealRayEntry β i j| ≤ 4 * e := by
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hεBn : ∀ i j, |ε * B i j| ≤ e := by
    intro i j
    rw [abs_mul, abs_of_nonneg hε]
    have hm := mul_le_mul hεupper (hB i j) (abs_nonneg _) zero_le_one
    simpa using hm
  have hεEn : ∀ i j, |ε * E i j| ≤ e := by
    intro i j
    rw [abs_mul, abs_of_nonneg hε]
    have hm := mul_le_mul hεupper (hE i j) (abs_nonneg _) zero_le_one
    simpa using hm
  have hε2En : ∀ i j, |ε ^ 2 * E i j| ≤ e := by
    intro i j
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have hm := mul_le_mul hε2 (hE i j) (abs_nonneg _) zero_le_one
    simpa using hm
  have b00 := abs_le.mp (hB 0 0)
  have b02 := abs_le.mp (hB 0 2)
  have b11 := abs_le.mp (hB 1 1)
  have b20 := abs_le.mp (hB 2 0)
  have b22 := abs_le.mp (hB 2 2)
  have bε10 := abs_le.mp (hεBn 1 0)
  have bε01 := abs_le.mp (hεBn 0 1)
  have bε12 := abs_le.mp (hεBn 1 2)
  have bε21 := abs_le.mp (hεBn 2 1)
  have e01 := abs_le.mp (hE 0 1)
  have e21 := abs_le.mp (hE 2 1)
  have eε00 := abs_le.mp (hεEn 0 0)
  have eε11 := abs_le.mp (hεEn 1 1)
  have eε20 := abs_le.mp (hεEn 2 0)
  have eε02 := abs_le.mp (hεEn 0 2)
  have eε22 := abs_le.mp (hεEn 2 2)
  have eε210 := abs_le.mp (hε2En 1 0)
  have eε212 := abs_le.mp (hε2En 1 2)
  have hHb := abs_le.mp hH
  have hκb := abs_le.mp hκ
  intro i j
  fin_cases i <;> fin_cases j <;>
    apply abs_le.mpr <;> constructor <;>
    norm_num [normalizedRayEntry, idealRayEntry, Fin.ext_iff] <;>
    linarith only [he, b00, b02, b11, b20, b22, bε10, bε01, bε12, bε21,
      e01, e21, eε00, eε11, eε20, eε02, eε22, eε210, eε212, hHb, hκb]

/-- The original moving-frame entries imply the coefficient hypothesis of
`ray_closeness_of_coefficient_error`. -/
theorem scaled_ray_entry_error
    {a ε h β e : ℝ} {B E : Fin 3 → Fin 3 → ℝ}
    (ha : a ≠ 0) (hε : 0 < ε) (hεupper : ε ≤ 1) (he : 0 ≤ e)
    (hB : ∀ i j, |ε * B i j / a| ≤ e) (hE : ∀ i j, |E i j / a| ≤ e)
    (hH : |ε ^ 2 * h / a - 1| ≤ e) (hκ : |B 2 1 / a - β| ≤ e) :
    ∀ i j, |scaledRayEntry a ε (parentEntry B E h) (frameSkew B) i j - idealRayEntry β i j| ≤ 4 * e := by
  intro i j
  rw [scaled_ray_entry_identity ha (ne_of_gt hε)]
  exact normalized_ray_entry_error hε.le hεupper he hB hE hH hκ i j

/-- A product difference estimate used to control the projection denominator. -/
theorem abs_product_difference
    {a b c d ea eb A B : ℝ}
    (ha : |a - c| ≤ ea) (hb : |b - d| ≤ eb)
    (hc : |c| ≤ A) (hd : |b| ≤ B) :
    |a * b - c * d| ≤ ea * B + A * eb := by
  have hea : 0 ≤ ea := le_trans (abs_nonneg _) ha
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hc
  calc
    |a * b - c * d| = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |a - c| * |b| + |c| * |b - d| := by
      simpa only [abs_mul] using abs_add_le ((a - c) * b) (c * (b - d))
    _ ≤ ea * B + A * eb := add_le_add
      (mul_le_mul ha hd (abs_nonneg _) hea)
      (mul_le_mul hc hb (abs_nonneg _) hA)

/-- The third velocity coordinate imposed by ray orthogonality. -/
noncomputable def velocityThird (P Q N U V : ℝ) : ℝ := -(P * U + Q * V) / N

/-- Squared norm of the scaled ray. -/
def rayDenominator (ε P Q N : ℝ) : ℝ := P ^ 2 + ε ^ 2 * Q ^ 2 + N ^ 2

/-- Elimination of the third velocity component and the denominator estimate
are consequences of the proved ray error. -/
theorem ray_geometric_bounds
    {Θ ρ ε P Q N P₀ Q₀ U V : ℝ}
    (hΘ : 1 ≤ Θ) (hρ : 0 ≤ ρ) (hρupper : ρ ≤ 1 / 2)
    (hP₀ : |P₀| ≤ Θ ^ 2) (hQ₀ : |Q₀| ≤ 2 * Θ ^ 2)
    (hP : |P - P₀| ≤ ρ) (hQ : |Q - Q₀| ≤ ρ) (hN : |N - 1| ≤ ρ) :
    1 / 2 ≤ N ∧ |P| ≤ 2 * Θ ^ 2 ∧ |Q| ≤ 3 * Θ ^ 2 ∧ |N| ≤ 2 ∧
      |velocityThird P Q N U V| ≤ 6 * Θ ^ 2 * (|U| + |V|) ∧
      1 / 4 ≤ rayDenominator ε P Q N ∧
      |rayDenominator ε P Q N - (1 + P₀ ^ 2)| ≤
        6 * ρ * Θ ^ 2 + 9 * ε ^ 2 * Θ ^ 4 := by
  have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
  have hn : 1 / 2 ≤ N := by have := (abs_le.mp hN).1; linarith
  have hnpos : 0 < N := by linarith
  have hp : |P| ≤ 2 * Θ ^ 2 := by
    have hh := abs_add_le (P - P₀) P₀
    have hh' : |P| ≤ ρ + Θ ^ 2 := by
      calc
        |P| = |(P - P₀) + P₀| := by congr 1; ring
        _ ≤ |P - P₀| + |P₀| := hh
        _ ≤ ρ + Θ ^ 2 := add_le_add hP hP₀
    linarith
  have hq : |Q| ≤ 3 * Θ ^ 2 := by
    have hh' : |Q| ≤ ρ + 2 * Θ ^ 2 := by
      calc
        |Q| = |(Q - Q₀) + Q₀| := by congr 1; ring
        _ ≤ |Q - Q₀| + |Q₀| := abs_add_le _ _
        _ ≤ ρ + 2 * Θ ^ 2 := add_le_add hQ hQ₀
    linarith
  have hnabs : |N| ≤ 2 := by rw [abs_of_pos hnpos]; have := (abs_le.mp hN).2; linarith
  have hL : 0 ≤ |U| + |V| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hw : |velocityThird P Q N U V| ≤ 6 * Θ ^ 2 * (|U| + |V|) := by
    unfold velocityThird
    rw [abs_div, abs_neg, abs_of_pos hnpos, div_le_iff₀ hnpos]
    have hb : |P * U + Q * V| ≤ 3 * Θ ^ 2 * (|U| + |V|) := by
      calc
        |P * U + Q * V| ≤ |P| * |U| + |Q| * |V| := by simpa only [abs_mul] using abs_add_le (P * U) (Q * V)
        _ ≤ (2 * Θ ^ 2) * |U| + (3 * Θ ^ 2) * |V| :=
          add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hq (abs_nonneg _))
        _ ≤ 3 * Θ ^ 2 * (|U| + |V|) := by nlinarith [sq_nonneg Θ, abs_nonneg U]
    have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 6 * Θ ^ 2 * (|U| + |V|))
    nlinarith only [hb, hmul]
  have hD : 1 / 4 ≤ rayDenominator ε P Q N := by
    unfold rayDenominator
    nlinarith [sq_nonneg P, mul_nonneg (sq_nonneg ε) (sq_nonneg Q)]
  have hPsum : |P + P₀| ≤ 3 * Θ ^ 2 := by linarith [abs_add_le P P₀]
  have hNsum : |N + 1| ≤ 3 := by have hh := abs_add_le N 1; norm_num at hh; linarith
  have hPsq : |P ^ 2 - P₀ ^ 2| ≤ 3 * ρ * Θ ^ 2 := by
    calc
      |P ^ 2 - P₀ ^ 2| = |P - P₀| * |P + P₀| := by rw [← abs_mul]; congr 1; ring
      _ ≤ ρ * (3 * Θ ^ 2) := mul_le_mul hP hPsum (abs_nonneg _) hρ
      _ = 3 * ρ * Θ ^ 2 := by ring
  have hNsq : |N ^ 2 - 1| ≤ 3 * ρ := by
    calc
      |N ^ 2 - 1| = |N - 1| * |N + 1| := by rw [← abs_mul]; congr 1; ring
      _ ≤ ρ * 3 := mul_le_mul hN hNsum (abs_nonneg _) hρ
      _ = 3 * ρ := by ring
  have hQsq : Q ^ 2 ≤ 9 * Θ ^ 4 := by
    have hsq := sq_le_sq₀ (abs_nonneg Q) (by positivity : 0 ≤ 3 * Θ ^ 2)
    have hh := hsq.mpr hq
    rw [sq_abs] at hh
    nlinarith only [hh]
  refine ⟨hn, hp, hq, hnabs, hw, hD, ?_⟩
  calc
    |rayDenominator ε P Q N - (1 + P₀ ^ 2)| =
        |(P ^ 2 - P₀ ^ 2) + (N ^ 2 - 1) + ε ^ 2 * Q ^ 2| := by
      unfold rayDenominator; congr 1; ring
    _ ≤ |P ^ 2 - P₀ ^ 2| + |N ^ 2 - 1| + ε ^ 2 * Q ^ 2 := by
      have h₁ := abs_add_le (P ^ 2 - P₀ ^ 2) (N ^ 2 - 1)
      have h₂ := abs_add_le ((P ^ 2 - P₀ ^ 2) + (N ^ 2 - 1)) (ε ^ 2 * Q ^ 2)
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg Q))] at h₂
      linarith
    _ ≤ 6 * ρ * Θ ^ 2 + 9 * ε ^ 2 * Θ ^ 4 := by
      have hqq := mul_le_mul_of_nonneg_left hQsq (sq_nonneg ε)
      have hrr := mul_le_mul_of_nonneg_left hΘ2 (by positivity : 0 ≤ 3 * ρ)
      nlinarith only [hPsq, hNsq, hqq, hrr]

/-- The three rows entering `J_v`, with the middle row multiplied by ε. -/
def normalizedVelocityEntry (ε H α κ : ℝ) (B E : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) : ℝ :=
  if i = 0 then
    (if j = 0 then B 0 0 + ε * E 0 0 else if j = 1 then α + E 0 1
      else B 0 2 + ε * E 0 2)
  else if i = 1 then
    (if j = 0 then H + ε * B 1 0 + ε ^ 2 * E 1 0
      else if j = 1 then B 1 1 + ε * E 1 1 else ε * B 1 2 + ε ^ 2 * E 1 2)
  else if j = 0 then B 2 0 + ε * E 2 0
    else if j = 1 then κ + E 2 1 else B 2 2 + ε * E 2 2

/-- The ideal scaled parent action on velocity coordinates. -/
def idealVelocityEntry (β : ℝ) (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if i = 2 ∧ j = 1 then β else 0

/-- Parent-gradient entries after ray and velocity rescaling. -/
noncomputable def scaledVelocityEntry (a ε : ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) : ℝ :=
  (if i = 1 then ε else 1) * (if j = 1 then 1 else ε) * M i j / a

theorem scaled_velocity_entry_identity
    {a ε h : ℝ} {B E : Fin 3 → Fin 3 → ℝ} (ha : a ≠ 0) :
    ∀ i j, scaledVelocityEntry a ε (parentEntry B E h) i j =
      normalizedVelocityEntry ε (ε ^ 2 * h / a) (B 0 1 / a) (B 2 1 / a)
        (fun i j => ε * B i j / a) (fun i j => E i j / a) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl] <;>
    norm_num [scaledVelocityEntry, parentEntry, normalizedVelocityEntry, Fin.ext_iff] <;>
    field_simp
  all_goals ring

theorem normalized_velocity_entry_error
    {ε H α κ β e : ℝ} {B E : Fin 3 → Fin 3 → ℝ}
    (hε : 0 ≤ ε) (hεupper : ε ≤ 1) (he : 0 ≤ e)
    (hB : ∀ i j, |B i j| ≤ e) (hE : ∀ i j, |E i j| ≤ e)
    (hH : |H - 1| ≤ e) (hα : |α - 1| ≤ e) (hκ : |κ - β| ≤ e) :
    ∀ i j, |normalizedVelocityEntry ε H α κ B E i j - idealVelocityEntry β i j| ≤ 3 * e := by
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hεBn : ∀ i j, |ε * B i j| ≤ e := by
    intro i j
    rw [abs_mul, abs_of_nonneg hε]
    simpa using mul_le_mul hεupper (hB i j) (abs_nonneg _) zero_le_one
  have hεEn : ∀ i j, |ε * E i j| ≤ e := by
    intro i j
    rw [abs_mul, abs_of_nonneg hε]
    simpa using mul_le_mul hεupper (hE i j) (abs_nonneg _) zero_le_one
  have hε2En : ∀ i j, |ε ^ 2 * E i j| ≤ e := by
    intro i j
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    simpa using mul_le_mul hε2 (hE i j) (abs_nonneg _) zero_le_one
  have b00 := abs_le.mp (hB 0 0)
  have b02 := abs_le.mp (hB 0 2)
  have b11 := abs_le.mp (hB 1 1)
  have b20 := abs_le.mp (hB 2 0)
  have b22 := abs_le.mp (hB 2 2)
  have bε10 := abs_le.mp (hεBn 1 0)
  have bε12 := abs_le.mp (hεBn 1 2)
  have e01 := abs_le.mp (hE 0 1)
  have e21 := abs_le.mp (hE 2 1)
  have eε00 := abs_le.mp (hεEn 0 0)
  have eε02 := abs_le.mp (hεEn 0 2)
  have eε11 := abs_le.mp (hεEn 1 1)
  have eε20 := abs_le.mp (hεEn 2 0)
  have eε22 := abs_le.mp (hεEn 2 2)
  have eε210 := abs_le.mp (hε2En 1 0)
  have eε212 := abs_le.mp (hε2En 1 2)
  have hHb := abs_le.mp hH
  have hαb := abs_le.mp hα
  have hκb := abs_le.mp hκ
  intro i j
  fin_cases i <;> fin_cases j <;> apply abs_le.mpr <;> constructor <;>
    norm_num [normalizedVelocityEntry, idealVelocityEntry, Fin.ext_iff] <;>
    linarith only [he, b00, b02, b11, b20, b22, bε10, bε12,
      e01, e21, eε00, eε02, eε11, eε20, eε22, eε210, eε212, hHb, hαb, hκb]

/-- The scalar pressure numerator in the scaled coordinates. -/
def velocityNumerator (A : Fin 3 → Fin 3 → ℝ) (P Q N U V W : ℝ) : ℝ :=
  P * (A 0 0 * U + A 0 1 * V + A 0 2 * W) +
  Q * (A 1 0 * U + A 1 1 * V + A 1 2 * W) +
  N * (A 2 0 * U + A 2 1 * V + A 2 2 * W)

theorem velocity_numerator_error
    {A : Fin 3 → Fin 3 → ℝ} {Θ ρ e β P Q N P₀ Q₀ U V W : ℝ}
    (hΘ : 1 ≤ Θ) (hρ : 0 ≤ ρ) (he : 0 ≤ e) (hβ : |β| ≤ 1)
    (hA : ∀ i j, |A i j - idealVelocityEntry β i j| ≤ e)
    (hp : |P| ≤ 2 * Θ ^ 2) (hq : |Q| ≤ 3 * Θ ^ 2) (hn : |N| ≤ 2)
    (hP : |P - P₀| ≤ ρ) (hQ : |Q - Q₀| ≤ ρ) (hN : |N - 1| ≤ ρ)
    (hw : |W| ≤ 6 * Θ ^ 2 * (|U| + |V|)) :
    |velocityNumerator A P Q N U V W - ((P₀ + β) * V + Q₀ * U)| ≤
      (49 * e * Θ ^ 4 + 2 * ρ) * (|U| + |V|) := by
  have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
  have hL : 0 ≤ |U| + |V| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hnorm : norm3 U V W ≤ 7 * Θ ^ 2 * (|U| + |V|) := by
    unfold norm3
    have hm := mul_le_mul_of_nonneg_right hΘ2 hL
    nlinarith only [hw, hm]
  have hrow : ∀ i, |(A i 0 - idealVelocityEntry β i 0) * U +
      (A i 1 - idealVelocityEntry β i 1) * V +
      (A i 2 - idealVelocityEntry β i 2) * W| ≤
      7 * e * Θ ^ 2 * (|U| + |V|) := by
    intro i
    have hh := three_term_bound (p := U) (q := V) (n := W) (hA i 0) (hA i 1) (hA i 2)
    have hm := mul_le_mul_of_nonneg_left hnorm he
    nlinarith only [hh, hm]
  have hrow0 := hrow 0
  have hrow1 := hrow 1
  have hrow2 := hrow 2
  norm_num [idealVelocityEntry, Fin.ext_iff] at hrow0 hrow1 hrow2
  have hJnear : |velocityNumerator A P Q N U V W - (P * V + Q * U + N * β * V)| ≤
      49 * e * Θ ^ 4 * (|U| + |V|) := by
    let r0 := A 0 0 * U + (A 0 1 - 1) * V + A 0 2 * W
    let r1 := (A 1 0 - 1) * U + A 1 1 * V + A 1 2 * W
    let r2 := A 2 0 * U + (A 2 1 - β) * V + A 2 2 * W
    have htri : |P * r0 + Q * r1 + N * r2| ≤
        (|P| + |Q| + |N|) * (7 * e * Θ ^ 2 * (|U| + |V|)) := by
      have h0 := mul_le_mul_of_nonneg_left hrow0 (abs_nonneg P)
      have h1 := mul_le_mul_of_nonneg_left hrow1 (abs_nonneg Q)
      have h2 := mul_le_mul_of_nonneg_left hrow2 (abs_nonneg N)
      have ht0 := abs_add_le (P * r0) (Q * r1)
      have ht1 := abs_add_le (P * r0 + Q * r1) (N * r2)
      simp only [abs_mul] at ht0 ht1
      dsimp [r0, r1, r2] at *
      nlinarith only [h0, h1, h2, ht0, ht1]
    have hs : |P| + |Q| + |N| ≤ 7 * Θ ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ 7 * e * Θ ^ 2 * (|U| + |V|))
    have hid : velocityNumerator A P Q N U V W - (P * V + Q * U + N * β * V) =
        P * r0 + Q * r1 + N * r2 := by unfold velocityNumerator r0 r1 r2; ring
    rw [hid]
    nlinarith only [htri, hm]
  have hRay : |P * V + Q * U + N * β * V - ((P₀ + β) * V + Q₀ * U)| ≤
      2 * ρ * (|U| + |V|) := by
    have hNb : |(N - 1) * β| ≤ ρ := by
      rw [abs_mul]
      exact (mul_le_mul hN hβ (abs_nonneg _) hρ).trans_eq (mul_one ρ)
    have hv : |P - P₀ + (N - 1) * β| ≤ 2 * ρ := by linarith [abs_add_le (P - P₀) ((N - 1) * β)]
    have hu : |Q - Q₀| ≤ 2 * ρ := by linarith
    have hh := three_term_bound (p := V) (q := U) (n := (0 : ℝ)) hv hu
      (show |(0 : ℝ)| ≤ 2 * ρ by simpa using (show 0 ≤ 2 * ρ by positivity))
    have hid : P * V + Q * U + N * β * V - ((P₀ + β) * V + Q₀ * U) =
        (P - P₀ + (N - 1) * β) * V + (Q - Q₀) * U + 0 * 0 := by ring
    rw [hid]
    simpa only [norm3, abs_zero, add_zero, add_comm] using hh
  have ht := abs_add_le
    (velocityNumerator A P Q N U V W - (P * V + Q * U + N * β * V))
    (P * V + Q * U + N * β * V - ((P₀ + β) * V + Q₀ * U))
  have hid : velocityNumerator A P Q N U V W - (P * V + Q * U + N * β * V) +
      (P * V + Q * U + N * β * V - ((P₀ + β) * V + Q₀ * U)) =
      velocityNumerator A P Q N U V W - ((P₀ + β) * V + Q₀ * U) := by ring
  rw [hid] at ht
  nlinarith only [ht, hJnear, hRay]

/-- The first two velocity rows before pressure projection. -/
def normalizedUnprojectedEntry (ε H α : ℝ) (B E : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) : ℝ :=
  if i = 0 then
    (if j = 0 then B 0 0 + ε * E 0 0 else if j = 1 then 2 * α + E 0 1
      else 2 * B 0 2 + ε * E 0 2)
  else if j = 0 then H + ε * B 1 0 - ε ^ 2 * α + ε ^ 2 * E 1 0
    else if j = 1 then B 1 1 + ε * E 1 1
    else ε * B 1 2 + ε * B 2 1 + ε ^ 2 * E 1 2

/-- Ideal entries of the unprojected two-component velocity equation. -/
def idealUnprojectedEntry (i j : Fin 3) : ℝ :=
  if i = 0 then (if j = 1 then 2 else 0) else if j = 0 then 1 else 0

/-- Exact first and second rows of the moving-frame velocity operator. -/
theorem scaled_unprojected_entry_identity
    {a ε h : ℝ} {B E : Fin 3 → Fin 3 → ℝ} (ha : a ≠ 0) :
    ∀ j, (scaledVelocityEntry a ε
        (fun i j => parentEntry B E h i j + frameSkew B i j) 0 j =
      normalizedUnprojectedEntry ε (ε ^ 2 * h / a) (B 0 1 / a)
        (fun i j => ε * B i j / a) (fun i j => E i j / a) 0 j) ∧
      (scaledVelocityEntry a ε
        (fun i j => parentEntry B E h i j + frameSkew B i j) 1 j =
      normalizedUnprojectedEntry ε (ε ^ 2 * h / a) (B 0 1 / a)
        (fun i j => ε * B i j / a) (fun i j => E i j / a) 1 j) := by
  intro j
  fin_cases j <;> constructor <;>
    simp only [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl] <;>
    norm_num [scaledVelocityEntry, parentEntry, frameSkew,
      normalizedUnprojectedEntry, Fin.ext_iff] <;> field_simp <;> ring

theorem normalized_unprojected_entry_error
    {ε H α e : ℝ} {B E : Fin 3 → Fin 3 → ℝ}
    (hε : 0 ≤ ε) (hεe : ε ≤ e) (he : 0 ≤ e) (heupper : e ≤ 1)
    (hB : ∀ i j, |B i j| ≤ e) (hE : ∀ i j, |E i j| ≤ e)
    (hH : |H - 1| ≤ e) (hα : |α - 1| ≤ e) :
    ∀ i j, |normalizedUnprojectedEntry ε H α B E i j - idealUnprojectedEntry i j| ≤ 5 * e := by
  have hεupper : ε ≤ 1 := hεe.trans heupper
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hε2e : ε ^ 2 ≤ e := by nlinarith
  have hεBn : ∀ i j, |ε * B i j| ≤ e := by
    intro i j
    rw [abs_mul, abs_of_nonneg hε]
    simpa using mul_le_mul hεupper (hB i j) (abs_nonneg _) zero_le_one
  have hεEn : ∀ i j, |ε * E i j| ≤ e := by
    intro i j
    rw [abs_mul, abs_of_nonneg hε]
    simpa using mul_le_mul hεupper (hE i j) (abs_nonneg _) zero_le_one
  have hε2En : ∀ i j, |ε ^ 2 * E i j| ≤ e := by
    intro i j
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    simpa using mul_le_mul hε2 (hE i j) (abs_nonneg _) zero_le_one
  have hαabs : |α| ≤ 2 := by
    have hh := abs_add_le (α - 1) 1
    norm_num at hh
    linarith
  have hαε : |ε ^ 2 * α| ≤ 2 * e := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have hh := mul_le_mul hε2e hαabs (abs_nonneg α) he
    nlinarith only [hh]
  have b00 := abs_le.mp (hB 0 0)
  have b02 := abs_le.mp (hB 0 2)
  have b11 := abs_le.mp (hB 1 1)
  have bε10 := abs_le.mp (hεBn 1 0)
  have bε12 := abs_le.mp (hεBn 1 2)
  have bε21 := abs_le.mp (hεBn 2 1)
  have e01 := abs_le.mp (hE 0 1)
  have eε00 := abs_le.mp (hεEn 0 0)
  have eε02 := abs_le.mp (hεEn 0 2)
  have eε11 := abs_le.mp (hεEn 1 1)
  have eε210 := abs_le.mp (hε2En 1 0)
  have eε212 := abs_le.mp (hε2En 1 2)
  have hHb := abs_le.mp hH
  have hαb := abs_le.mp hα
  have hαεb := abs_le.mp hαε
  intro i j
  fin_cases i <;> fin_cases j <;> apply abs_le.mpr <;> constructor <;>
    norm_num [normalizedUnprojectedEntry, idealUnprojectedEntry, Fin.ext_iff] <;>
    linarith only [he, b00, b02, b11, bε10, bε12, bε21,
      e01, eε00, eε02, eε11, eε210, eε212, hHb, hαb, hαεb]

/-- A quotient difference bound requiring only the quantitative lower
bounds actually available for the ray denominator. -/
theorem quotient_difference_bound
    {P P₀ D D₀ ρ d A : ℝ}
    (hD : 1 / 4 ≤ D) (hD₀ : 1 ≤ D₀)
    (hP : |P - P₀| ≤ ρ) (hP₀ : |P₀| ≤ A) (hDD : |D - D₀| ≤ d) :
    |P / D - P₀ / D₀| ≤ 4 * ρ + 4 * A * d := by
  have hDp : 0 < D := by linarith
  have hD₀p : 0 < D₀ := by linarith
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hP
  have hd : 0 ≤ d := (abs_nonneg _).trans hDD
  have hA : 0 ≤ A := (abs_nonneg _).trans hP₀
  have hprod : 1 / 4 ≤ D * D₀ := by nlinarith only [hD, hD₀, hDp]
  have hn := abs_product_difference hP
    (show |D₀ - D| ≤ d by simpa only [abs_sub_comm] using hDD)
    hP₀ (le_of_eq (abs_of_pos hD₀p))
  have hid : P / D - P₀ / D₀ = (P * D₀ - P₀ * D) / (D * D₀) := by field_simp
  rw [hid, abs_div, abs_of_pos (mul_pos hDp hD₀p), div_le_iff₀ (mul_pos hDp hD₀p)]
  have h₁ := mul_le_mul_of_nonneg_left hD (mul_nonneg hρ hD₀p.le)
  have h₂ := mul_le_mul_of_nonneg_left hprod (mul_nonneg hA hd)
  nlinarith only [hn, h₁, h₂]

/-- Quantitative stability of the two pressure projection components. -/
theorem velocity_projection_error
    {Θ ρ d j ε P Q D P₀ D₀ J J₀ U V : ℝ}
    (hΘ : 1 ≤ Θ) (hρ : 0 ≤ ρ) (hd : 0 ≤ d) (_hj : 0 ≤ j) (hjupper : j ≤ 1)
    (hD : 1 / 4 ≤ D) (hD₀ : 1 ≤ D₀)
    (hP : |P - P₀| ≤ ρ) (hP₀ : |P₀| ≤ Θ ^ 2)
    (hp : |P| ≤ 2 * Θ ^ 2) (hq : |Q| ≤ 3 * Θ ^ 2)
    (hDD : |D - D₀| ≤ d) (hJ : |J - J₀| ≤ j * (|U| + |V|))
    (hJ₀ : |J₀| ≤ 2 * Θ ^ 2 * (|U| + |V|)) :
    |2 * P * J / D - 2 * P₀ * J₀ / D₀| + |2 * ε ^ 2 * Q * J / D| ≤
      (16 * Θ ^ 2 * j + 16 * ρ * Θ ^ 2 + 16 * Θ ^ 4 * d +
        72 * ε ^ 2 * Θ ^ 4) * (|U| + |V|) := by
  have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
  have hL : 0 ≤ |U| + |V| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hDp : 0 < D := by linarith
  have hD₀p : 0 < D₀ := by linarith
  have hratio := quotient_difference_bound hD hD₀ hP hP₀ hDD
  have hratio0 : |P₀ / D₀| ≤ Θ ^ 2 := by
    rw [abs_div, abs_of_pos hD₀p, div_le_iff₀ hD₀p]
    have hm := mul_le_mul_of_nonneg_left hD₀ (sq_nonneg Θ)
    nlinarith only [hP₀, hm]
  have hJabs : |J| ≤ 3 * Θ ^ 2 * (|U| + |V|) := by
    have ht := abs_add_le (J - J₀) J₀
    have hid : J - J₀ + J₀ = J := by ring
    rw [hid] at ht
    have hm₁ := mul_le_mul_of_nonneg_right hjupper hL
    have hm₂ := mul_le_mul_of_nonneg_right hΘ2 hL
    nlinarith only [ht, hJ, hJ₀, hm₁, hm₂]
  have hratioP : |P / D| ≤ 8 * Θ ^ 2 := by
    rw [abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
    have hm := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 8 * Θ ^ 2)
    nlinarith only [hp, hm]
  have hU : |2 * P * J / D - 2 * P₀ * J₀ / D₀| ≤
      (16 * Θ ^ 2 * j + 16 * ρ * Θ ^ 2 + 16 * Θ ^ 4 * d) * (|U| + |V|) := by
    have hh := abs_product_difference hratio hJ hratio0 hJabs
    have hbetter : |(P / D) * J - (P₀ / D₀) * J₀| ≤
        (8 * Θ ^ 2) * (j * (|U| + |V|)) +
          (4 * ρ + 4 * Θ ^ 2 * d) * (2 * Θ ^ 2 * (|U| + |V|)) := by
      have ht := abs_add_le ((P / D) * (J - J₀)) (((P / D) - (P₀ / D₀)) * J₀)
      have h₁ := mul_le_mul hratioP hJ (abs_nonneg _) (by positivity : 0 ≤ 8 * Θ ^ 2)
      have h₂ := mul_le_mul hratio hJ₀ (abs_nonneg _)
        (by positivity : 0 ≤ 4 * ρ + 4 * Θ ^ 2 * d)
      have hid : (P / D) * (J - J₀) + ((P / D) - (P₀ / D₀)) * J₀ =
          (P / D) * J - (P₀ / D₀) * J₀ := by ring
      rw [hid] at ht
      simp only [abs_mul] at ht
      nlinarith only [ht, h₁, h₂]
    have hid : 2 * P * J / D - 2 * P₀ * J₀ / D₀ =
        2 * ((P / D) * J - (P₀ / D₀) * J₀) := by ring
    rw [hid, abs_mul]
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [hbetter]
  have hV : |2 * ε ^ 2 * Q * J / D| ≤ 72 * ε ^ 2 * Θ ^ 4 * (|U| + |V|) := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg ε), abs_of_pos hDp, div_le_iff₀ hDp]
    have hh := mul_le_mul hq hJabs (abs_nonneg J) (by positivity : 0 ≤ 3 * Θ ^ 2)
    have hm₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * ε ^ 2)
    have hm₂ := mul_le_mul_of_nonneg_left hD
      (by positivity : 0 ≤ 72 * ε ^ 2 * Θ ^ 4 * (|U| + |V|))
    nlinarith only [hm₁, hm₂]
  nlinarith only [hU, hV]

/-- The first normalized velocity equation with pressure projection. -/
noncomputable def velocityFirstRhs
    (A C : Fin 3 → Fin 3 → ℝ) (ε P Q N U V : ℝ) : ℝ :=
  let W := velocityThird P Q N U V;
  -(C 0 0 * U + C 0 1 * V + C 0 2 * W) +
    2 * P * velocityNumerator A P Q N U V W / rayDenominator ε P Q N

/-- The second normalized velocity equation with pressure projection. -/
noncomputable def velocitySecondRhs
    (A C : Fin 3 → Fin 3 → ℝ) (ε P Q N U V : ℝ) : ℝ :=
  let W := velocityThird P Q N U V;
  -(C 1 0 * U + C 1 1 * V + C 1 2 * W) +
    2 * ε ^ 2 * Q * velocityNumerator A P Q N U V W / rayDenominator ε P Q N

/-- The full pressure projection is a small matrix perturbation, with an
explicit constant and the power of Θ used in the source. -/
theorem velocity_rhs_error
    {A C : Fin 3 → Fin 3 → ℝ} {Θ e ε β P Q N P₀ Q₀ U V : ℝ}
    (hΘ : 1 ≤ Θ) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hsmall : 10000 * e * Θ ^ 5 ≤ 1) (hβ : |β| ≤ 1)
    (hA : ∀ i j, |A i j - idealVelocityEntry β i j| ≤ 3 * e)
    (hC : ∀ i j, |C i j - idealUnprojectedEntry i j| ≤ 5 * e)
    (hP₀ : |P₀| ≤ Θ ^ 2) (hQ₀ : |Q₀| ≤ 2 * Θ ^ 2)
    (hP : |P - P₀| ≤ 800 * e * Θ ^ 5)
    (hQ : |Q - Q₀| ≤ 800 * e * Θ ^ 5)
    (hN : |N - 1| ≤ 800 * e * Θ ^ 5) :
    |velocityFirstRhs A C ε P Q N U V -
        (-2 * V + 2 * P₀ * ((P₀ + β) * V + Q₀ * U) / (1 + P₀ ^ 2))| +
      |velocitySecondRhs A C ε P Q N U V + U| ≤
        200000 * e * Θ ^ 12 * (|U| + |V|) := by
  have hΘ0 : 0 ≤ Θ := by linarith
  have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
  have hΘ5 : 1 ≤ Θ ^ 5 := one_le_pow₀ hΘ
  have heupper : e ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hΘ5 he
    nlinarith only [hsmall, hm]
  have hεupper : ε ≤ 1 := hεe.trans heupper
  have hε2e : ε ^ 2 ≤ e := by nlinarith only [hε, hεupper, hεe]
  let ρ := 800 * e * Θ ^ 5
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρupper : ρ ≤ 1 / 2 := by dsimp [ρ]; nlinarith only [hsmall]
  obtain ⟨hn, hp, hq, hnabs, hw, hD, hDD⟩ :=
    ray_geometric_bounds (ε := ε) (U := U) (V := V) hΘ hρ hρupper hP₀ hQ₀ hP hQ hN
  let W := velocityThird P Q N U V
  let D := rayDenominator ε P Q N
  let D₀ := 1 + P₀ ^ 2
  let J := velocityNumerator A P Q N U V W
  let J₀ := (P₀ + β) * V + Q₀ * U
  let j := 147 * e * Θ ^ 4 + 2 * ρ
  let d := 6 * ρ * Θ ^ 2 + 9 * ε ^ 2 * Θ ^ 4
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have h45 : Θ ^ 4 ≤ Θ ^ 5 := pow_le_pow_right₀ hΘ (by decide)
  have hjupper : j ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left h45 (by positivity : 0 ≤ 147 * e)
    dsimp [j, ρ]
    nlinarith only [hsmall, hm]
  have hJ : |J - J₀| ≤ j * (|U| + |V|) := by
    have hh := velocity_numerator_error hΘ hρ (by positivity : 0 ≤ 3 * e) hβ hA hp hq hnabs hP hQ hN hw
    dsimp [J, J₀, W, j]
    nlinarith only [hh]
  have hJ₀ : |J₀| ≤ 2 * Θ ^ 2 * (|U| + |V|) := by
    have hcoef : |P₀ + β| ≤ 2 * Θ ^ 2 := by linarith [abs_add_le P₀ β]
    have hh := three_term_bound (p := V) (q := U) (n := (0 : ℝ)) hcoef hQ₀
      (show |(0 : ℝ)| ≤ 2 * Θ ^ 2 by simp; positivity)
    dsimp [J₀]
    simpa only [zero_mul, add_zero, norm3, abs_zero, add_comm] using hh
  have hD₀ : 1 ≤ D₀ := by dsimp [D₀]; nlinarith [sq_nonneg P₀]
  have hproj := velocity_projection_error (ε := ε) hΘ hρ hd hj hjupper hD hD₀ hP hP₀ hp hq hDD hJ hJ₀
  have hL : 0 ≤ |U| + |V| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hnorm : norm3 U V W ≤ 7 * Θ ^ 2 * (|U| + |V|) := by
    unfold norm3
    have hm := mul_le_mul_of_nonneg_right hΘ2 hL
    nlinarith only [hw, hm]
  have hrow : ∀ i, |(C i 0 - idealUnprojectedEntry i 0) * U +
      (C i 1 - idealUnprojectedEntry i 1) * V +
      (C i 2 - idealUnprojectedEntry i 2) * W| ≤
      35 * e * Θ ^ 2 * (|U| + |V|) := by
    intro i
    have hh := three_term_bound (p := U) (q := V) (n := W) (hC i 0) (hC i 1) (hC i 2)
    have hm := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 5 * e)
    nlinarith only [hh, hm]
  have hu := hrow 0
  have hv := hrow 1
  norm_num [idealUnprojectedEntry, Fin.ext_iff] at hu hv
  have htU := abs_add_le (-(C 0 0 * U + (C 0 1 - 2) * V + C 0 2 * W))
    (2 * P * J / D - 2 * P₀ * J₀ / D₀)
  have htV := abs_add_le (-((C 1 0 - 1) * U + C 1 1 * V + C 1 2 * W))
    (2 * ε ^ 2 * Q * J / D)
  rw [abs_neg] at htU htV
  have hUeq : velocityFirstRhs A C ε P Q N U V -
      (-2 * V + 2 * P₀ * ((P₀ + β) * V + Q₀ * U) / (1 + P₀ ^ 2)) =
      -(C 0 0 * U + (C 0 1 - 2) * V + C 0 2 * W) +
        (2 * P * J / D - 2 * P₀ * J₀ / D₀) := by
    dsimp [velocityFirstRhs, W, J, J₀, D, D₀]; ring
  have hVeq : velocitySecondRhs A C ε P Q N U V + U =
      -((C 1 0 - 1) * U + C 1 1 * V + C 1 2 * W) + 2 * ε ^ 2 * Q * J / D := by
    dsimp [velocitySecondRhs, W, J, D]; ring
  rw [hUeq, hVeq]
  have hcoefficient : 70 * e * Θ ^ 2 +
      (16 * Θ ^ 2 * j + 16 * ρ * Θ ^ 2 + 16 * Θ ^ 4 * d + 72 * ε ^ 2 * Θ ^ 4) ≤
      200000 * e * Θ ^ 12 := by
    have h2 : Θ ^ 2 ≤ Θ ^ 12 := pow_le_pow_right₀ hΘ (by decide)
    have h4 : Θ ^ 4 ≤ Θ ^ 12 := pow_le_pow_right₀ hΘ (by decide)
    have h6 : Θ ^ 6 ≤ Θ ^ 12 := pow_le_pow_right₀ hΘ (by decide)
    have h7 : Θ ^ 7 ≤ Θ ^ 12 := pow_le_pow_right₀ hΘ (by decide)
    have h8 : Θ ^ 8 ≤ Θ ^ 12 := pow_le_pow_right₀ hΘ (by decide)
    have h11 : Θ ^ 11 ≤ Θ ^ 12 := pow_le_pow_right₀ hΘ (by decide)
    have he2 := mul_le_mul_of_nonneg_left h2 he
    have he4 := mul_le_mul_of_nonneg_left h4 he
    have he6 := mul_le_mul_of_nonneg_left h6 he
    have he7 := mul_le_mul_of_nonneg_left h7 he
    have he8 := mul_le_mul_of_nonneg_left h8 he
    have he11 := mul_le_mul_of_nonneg_left h11 he
    have hε4 := mul_le_mul_of_nonneg_right hε2e (by positivity : 0 ≤ Θ ^ 4)
    have hε8 := mul_le_mul_of_nonneg_right hε2e (by positivity : 0 ≤ Θ ^ 8)
    dsimp [j, d, ρ]
    nlinarith only [he2, he4, he6, he7, he8, he11, hε4, hε8,
      mul_nonneg he (pow_nonneg hΘ0 12)]
  have hm := mul_le_mul_of_nonneg_right hcoefficient hL
  nlinarith only [htU, htV, hu, hv, hproj, hm]

end EulerPacketRay

end

section

open Set

namespace EulerPacketBridge

open EulerPacketGrowth EulerPacketPerturbation EulerPacketRay

/-- The first component of the ideal normalized velocity vector field. -/
noncomputable def idealVelocityFirst (β t U V : ℝ) : ℝ :=
  -2 * V + 2 * (β * t ^ 2) * (((β * t ^ 2) + β) * V + (-2 * β * t) * U) /
    (1 + (β * t ^ 2) ^ 2)

/-- The exact forced scalar flux equation obtained from the two velocity
components.  The forcing is the actual vector-field discrepancy. -/
theorem velocity_scalar_flux
    {β t u₁ v₁ : ℝ} {U V : ℝ → ℝ}
    (hU : HasDerivAt U u₁ t) (hV : HasDerivAt V v₁ t) :
    HasDerivAt V (-U t + (v₁ + U t)) t ∧
    HasDerivAt (fun s => (1 + (β * s ^ 2) ^ 2) * (-U s))
      (2 * (1 - β * (β * t ^ 2)) * V t + (1 + (β * t ^ 2) ^ 2) *
        (-u₁ + idealVelocityFirst β t (U t) (V t))) t := by
  refine ⟨hV.congr_deriv (by ring), ?_⟩
  have hD : HasDerivAt (fun s : ℝ => 1 + (β * s ^ 2) ^ 2) (4 * β ^ 2 * t ^ 3) t := by
    convert! ((((hasDerivAt_id t).pow 2).const_mul β).pow 2).const_add 1 using 1
    simp only [Pi.pow_apply, id_eq]
    ring
  apply (hD.mul hU.neg).congr_deriv
  have hden : 1 + (β * t ^ 2) ^ 2 ≠ 0 := by positivity
  dsimp [idealVelocityFirst]
  field_simp
  ring

theorem continuousOn_idealVelocityFirst
    {β : ℝ} {I : Set ℝ} {U V : ℝ → ℝ}
    (hU : ContinuousOn U I) (hV : ContinuousOn V I) :
    ContinuousOn (fun t => idealVelocityFirst β t (U t) (V t)) I := by
  unfold idealVelocityFirst
  have hden : ∀ t ∈ I, 1 + (β * t ^ 2) ^ 2 ≠ 0 := by intro t _; positivity
  have hId : ContinuousOn (fun t : ℝ => t) I := continuousOn_id
  fun_prop

/-- Any continuously differentiable velocity solution inherits the precise
relative scalar stability estimate once its vector field has been bounded.
The preceding matrix and ray theorems provide that bound. -/
theorem velocity_relative_error_order29
    {σ Θ T e lam : ℝ} {F F₁ G G₁ Z Z₁ U U₁ V V₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 ≤ T) (hT : T ≤ Θ) (he : 0 ≤ e) (hlam : 0 ≤ lam)
    (hsmall : 40 * e * Θ ^ 21 ≤ 1)
    (hF : ∀ t, 0 ≤ t → HasDerivAt F (F₁ t) t)
    (hG : ∀ t, 0 ≤ t → HasDerivAt G (G₁ t) t)
    (hfluxF : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * F₁ s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * F t) t)
    (hfluxG : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * G₁ s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * G t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hG₁0 : G₁ 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U (U₁ t) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V (V₁ t) t)
    (hU₁c : ContinuousOn U₁ (Icc 0 T)) (hV₁c : ContinuousOn V₁ (Icc 0 T))
    (hZ : ∀ t ∈ Icc 0 T, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hU0 : U 0 = -lam) (hV0 : V 0 = 1) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam)
    (herror : ∀ t ∈ Icc 0 T,
      |U₁ t - idealVelocityFirst (σ ^ 2) t (U t) (V t)| + |V₁ t + U t| ≤
        (e * Θ ^ 12) * (|U t| + |V t|)) :
    ∀ t ∈ Icc 0 T,
      |V t - Z t| + |U t + Z₁ t| ≤ 800 * e * Θ ^ 29 * (1 + lam) * F t := by
  let f : ℝ → ℝ := fun t => V₁ t + U t
  let g : ℝ → ℝ := fun t => -U₁ t + idealVelocityFirst (σ ^ 2) t (U t) (V t)
  have hUc : ContinuousOn U (Icc 0 T) := fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc 0 T) := fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Icc 0 T) := hV₁c.add hUc
  have hgc : ContinuousOn g (Icc 0 T) := hU₁c.neg.add (continuousOn_idealVelocityFirst hUc hVc)
  have hY : ∀ t ∈ Icc 0 T, HasDerivAt V ((-U t) + f t) t := by
    intro t ht
    exact (velocity_scalar_flux (β := σ ^ 2) (hU t ht) (hV t ht)).1
  have hfluxY : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * (-U s))
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * V t + (1 + (σ ^ 2 * t ^ 2) ^ 2) * g t) t := by
    intro t ht
    exact (velocity_scalar_flux (β := σ ^ 2) (hU t ht) (hV t ht)).2
  have hforcing : ∀ t ∈ Icc 0 T, |f t| + |g t| ≤ (e * Θ ^ 12) * (|V t| + |-U t|) := by
    intro t ht
    have hh := herror t ht
    have hg : |g t| = |U₁ t - idealVelocityFirst (σ ^ 2) t (U t) (V t)| := by
      dsimp [g]
      rw [neg_add_eq_sub, abs_sub_comm]
    rw [hg, abs_neg]
    dsimp [f]
    nlinarith only [hh]
  have hminusU0 : -U 0 = lam := by rw [hU0, neg_neg]
  have hresult := equation30_relative_error_order29 hσ hσsmall hΘ hT0 hT he hlam hsmall
    hF hG hfluxF hfluxG hF0 hF₁0 hG₁0 hY hfluxY hZ hfluxZ
    hV0 hminusU0 hZ0 hZ₁0 hfc hgc hforcing
  intro t ht
  have hh := hresult t ht
  have hid : -U t - Z₁ t = -(U t + Z₁ t) := by ring
  simpa only [hid, abs_neg] using hh

/-- Ray coefficient bounds imply the velocity vector-field discrepancy.
The ray error and the nonvanishing third coordinate are conclusions of
the actual ray ODE, not premises. -/
theorem ray_controlled_velocity_error
    {β Θ T e ε : ℝ} {R A C : ℝ → Fin 3 → Fin 3 → ℝ} {P Q N : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβupper : β ≤ 1) (hΘ : 1 ≤ Θ) (hT0 : 0 ≤ T) (hT : T ≤ Θ)
    (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e) (hsmall : 10000 * e * Θ ^ 5 ≤ 1)
    (hRc : ∀ i j, ContinuousOn (fun t => R t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P
      (R t 0 0 * P t + R t 0 1 * Q t + R t 0 2 * N t) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q
      (R t 1 0 * P t + R t 1 1 * Q t + R t 1 2 * N t) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivAt N
      (R t 2 0 * P t + R t 2 1 * Q t + R t 2 2 * N t) t)
    (hRclose : ∀ t ∈ Icc 0 T, ∀ i j, |R t i j - idealRayEntry β i j| ≤ 4 * e)
    (hAclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j - idealVelocityEntry β i j| ≤ 3 * e)
    (hCclose : ∀ t ∈ Icc 0 T, ∀ i j, |C t i j - idealUnprojectedEntry i j| ≤ 5 * e)
    (hinitial : norm3 (P 0) (Q 0) (N 0 - 1) ≤ e) :
    ∀ t ∈ Icc 0 T, 1 / 2 ≤ N t ∧ ∀ U V : ℝ,
      |velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) U V -
          idealVelocityFirst β t U V| +
        |velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) U V + U| ≤
          200000 * e * Θ ^ 12 * (|U| + |V|) := by
  have hΘ0 : 0 ≤ Θ := by linarith
  have hsmallR : 400 * (4 * e) * Θ ^ 5 ≤ 1 := by
    have hnonneg : 0 ≤ e * Θ ^ 5 := by positivity
    nlinarith only [hsmall, hnonneg]
  have hinitialR : norm3 (P 0) (Q 0) (N 0 - 1) ≤ 4 * e := by linarith
  have hray := ray_closeness_of_coefficient_error hβ hβupper hΘ hT0 hT
    (by positivity : 0 ≤ 4 * e) hsmallR hRc hP hQ hN hRclose hinitialR
  intro t ht
  obtain ⟨herr, hn⟩ := hray t ht
  refine ⟨hn, ?_⟩
  intro U V
  have herrorP : |P t - β * t ^ 2| ≤ 800 * e * Θ ^ 5 := by
    unfold norm3 at herr
    nlinarith only [herr, abs_nonneg (Q t + 2 * β * t), abs_nonneg (N t - 1)]
  have herrorQ : |Q t - (-2 * β * t)| ≤ 800 * e * Θ ^ 5 := by
    unfold norm3 at herr
    have hid : Q t - (-2 * β * t) = Q t + 2 * β * t := by ring
    rw [hid]
    nlinarith only [herr, abs_nonneg (P t - β * t ^ 2), abs_nonneg (N t - 1)]
  have herrorN : |N t - 1| ≤ 800 * e * Θ ^ 5 := by
    unfold norm3 at herr
    nlinarith only [herr, abs_nonneg (P t - β * t ^ 2), abs_nonneg (Q t + 2 * β * t)]
  have htΘ : t ≤ Θ := ht.2.trans hT
  have ht2 : t ^ 2 ≤ Θ ^ 2 := (sq_le_sq₀ ht.1 hΘ0).mpr htΘ
  have hP₀ : |β * t ^ 2| ≤ Θ ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg hβ (sq_nonneg t))]
    have hh := mul_le_mul_of_nonneg_right hβupper (sq_nonneg t)
    nlinarith only [hh, ht2]
  have hQ₀ : |-2 * β * t| ≤ 2 * Θ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg ht.1]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have htTheta2 : t ≤ Θ ^ 2 := by nlinarith only [htΘ, hΘ]
    have hh := mul_le_mul_of_nonneg_right hβupper ht.1
    nlinarith only [hh, htTheta2]
  have hβabs : |β| ≤ 1 := by rwa [abs_of_nonneg hβ]
  exact velocity_rhs_error hΘ he hε hεe hsmall hβabs
    (hAclose t ht) (hCclose t ht) hP₀ hQ₀ herrorP herrorQ herrorN

theorem continuousOn_velocity_rhs
    {ε : ℝ} {I : Set ℝ} {A C : ℝ → Fin 3 → Fin 3 → ℝ} {P Q N U V : ℝ → ℝ}
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) I)
    (hCc : ∀ i j, ContinuousOn (fun t => C t i j) I)
    (hP : ContinuousOn P I) (hQ : ContinuousOn Q I) (hN : ContinuousOn N I)
    (hU : ContinuousOn U I) (hV : ContinuousOn V I)
    (hNne : ∀ t ∈ I, N t ≠ 0) :
    ContinuousOn (fun t => velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) I ∧
    ContinuousOn (fun t => velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) I := by
  have hW : ContinuousOn (fun t => velocityThird (P t) (Q t) (N t) (U t) (V t)) I := by
    unfold velocityThird
    exact ((hP.mul hU).add (hQ.mul hV)).neg.div hN hNne
  have hD : ContinuousOn (fun t => rayDenominator ε (P t) (Q t) (N t)) I := by
    unfold rayDenominator
    fun_prop
  have hDne : ∀ t ∈ I, rayDenominator ε (P t) (Q t) (N t) ≠ 0 := by
    intro t ht
    have hn : 0 < N t ^ 2 := sq_pos_of_ne_zero (hNne t ht)
    unfold rayDenominator
    positivity
  have hJ : ContinuousOn (fun t => velocityNumerator (A t) (P t) (Q t) (N t)
      (U t) (V t) (velocityThird (P t) (Q t) (N t) (U t) (V t))) I := by
    unfold velocityNumerator
    fun_prop
  constructor
  · exact ((((hCc 0 0).mul hU).add ((hCc 0 1).mul hV)).add
      ((hCc 0 2).mul hW)).neg.add (((hP.const_mul 2).mul hJ).div hD hDne)
  · exact ((((hCc 1 0).mul hU).add ((hCc 1 1).mul hV)).add
      ((hCc 1 2).mul hW)).neg.add (((hQ.const_mul (2 * ε ^ 2)).mul hJ).div hD hDne)

/-- The complete finite-dimensional stability bridge: actual ray and
velocity equations with controlled matrix coefficients imply the relative
`Θ^29` error.  All denominator and Duhamel bounds are derived above. -/
theorem controlled_velocity_relative_error
    {σ Θ T e ε lam : ℝ} {F F₁ G G₁ Z Z₁ U V P Q N : ℝ → ℝ}
    {R A C : ℝ → Fin 3 → Fin 3 → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 ≤ T) (hT : T ≤ Θ) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hlam : 0 ≤ lam) (hsmall : 8000000 * e * Θ ^ 21 ≤ 1)
    (hF : ∀ t, 0 ≤ t → HasDerivAt F (F₁ t) t)
    (hG : ∀ t, 0 ≤ t → HasDerivAt G (G₁ t) t)
    (hfluxF : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * F₁ s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * F t) t)
    (hfluxG : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * G₁ s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * G t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hG₁0 : G₁ 0 = 1)
    (hRc : ∀ i j, ContinuousOn (fun t => R t i j) (Icc 0 T))
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hCc : ∀ i j, ContinuousOn (fun t => C t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P
      (R t 0 0 * P t + R t 0 1 * Q t + R t 0 2 * N t) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q
      (R t 1 0 * P t + R t 1 1 * Q t + R t 1 2 * N t) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivAt N
      (R t 2 0 * P t + R t 2 1 * Q t + R t 2 2 * N t) t)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U
      (velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V
      (velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) t)
    (hRclose : ∀ t ∈ Icc 0 T, ∀ i j, |R t i j - idealRayEntry (σ ^ 2) i j| ≤ 4 * e)
    (hAclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j - idealVelocityEntry (σ ^ 2) i j| ≤ 3 * e)
    (hCclose : ∀ t ∈ Icc 0 T, ∀ i j, |C t i j - idealUnprojectedEntry i j| ≤ 5 * e)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hrayInitial : norm3 (P 0) (Q 0) (N 0 - 1) ≤ e)
    (hU0 : U 0 = -lam) (hV0 : V 0 = 1) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam) :
    ∀ t ∈ Icc 0 T,
      |V t - Z t| + |U t + Z₁ t| ≤ 160000000 * e * Θ ^ 29 * (1 + lam) * F t := by
  have hσsq : σ ^ 2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  have hgeomSmall : 10000 * e * Θ ^ 5 ≤ 1 := by
    have hh := pow_le_pow_right₀ hΘ (show 5 ≤ 21 by decide)
    have hm := mul_le_mul_of_nonneg_left hh he
    have hp : 0 ≤ e * Θ ^ 21 := by positivity
    nlinarith only [hsmall, hm, hp]
  have hcontrol := ray_controlled_velocity_error (sq_nonneg σ) hσsq hΘ hT0 hT he hε hεe
    hgeomSmall hRc hP hQ hN hRclose hAclose hCclose hrayInitial
  have hPc : ContinuousOn P (Icc 0 T) := fun t ht => (hP t ht).continuousAt.continuousWithinAt
  have hQc : ContinuousOn Q (Icc 0 T) := fun t ht => (hQ t ht).continuousAt.continuousWithinAt
  have hNc : ContinuousOn N (Icc 0 T) := fun t ht => (hN t ht).continuousAt.continuousWithinAt
  have hUc : ContinuousOn U (Icc 0 T) := fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc 0 T) := fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have hNne : ∀ t ∈ Icc 0 T, N t ≠ 0 := by
    intro t ht
    have hh := (hcontrol t ht).1
    linarith
  obtain ⟨hU₁c, hV₁c⟩ := continuousOn_velocity_rhs (ε := ε) hAc hCc hPc hQc hNc hUc hVc hNne
  have hsmall' : 40 * (200000 * e) * Θ ^ 21 ≤ 1 := by nlinarith only [hsmall]
  have herror : ∀ t ∈ Icc 0 T,
      |velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t) -
        idealVelocityFirst (σ ^ 2) t (U t) (V t)| +
      |velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t) + U t| ≤
        ((200000 * e) * Θ ^ 12) * (|U t| + |V t|) := by
    intro t ht
    exact (hcontrol t ht).2 (U t) (V t)
  have hh := velocity_relative_error_order29 hσ hσsmall hΘ hT0 hT
    (by positivity : 0 ≤ 200000 * e) hlam hsmall'
    hF hG hfluxF hfluxG hF0 hF₁0 hG₁0 hU hV hU₁c hV₁c hZ hfluxZ hU0 hV0 hZ0 hZ₁0 herror
  intro t ht
  have h := hh t ht
  nlinarith only [h]

end EulerPacketBridge

end

section

open Set

namespace EulerPacketFrameStability

open Real EulerPacketGrowth EulerPacketPerturbation EulerPacketRay EulerPacketBridge

/-- Exact relation between the original and inverted logarithmic slopes. -/
theorem inverted_logarithmic_identity
    {ε y : ℝ} {V V₁ : ℝ → ℝ} (hε : ε ≠ 0) (hy : y ≠ 0)
    (hV : V (y⁻¹ / ε) ≠ 0) :
    y ^ 2 * (-ε * invertedScalarDeriv ε V V₁ y / invertedScalar ε V y) - ε * y =
      V₁ (y⁻¹ / ε) / V (y⁻¹ / ε) := by
  have halg (v w : ℝ) (hv : v ≠ 0) :
      y ^ 2 * (-ε * (-v / y ^ 2 - w / (ε * y ^ 3)) / (v / y)) - ε * y = w / v := by
    field_simp
    ring
  exact halg (V (y⁻¹ / ε)) (V₁ (y⁻¹ / ε)) hV

/-- The logarithmic slope is bounded uniformly in the initial nonnegative
slope after time one. -/
theorem equation30_primary_logderivative_bound
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ t, 1 ≤ t → |V₁ t / V t| ≤ 4 := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hVp := equation30_global_positive hε hεsmall hV hflux hV0 hV₁0 t htpos.le
  by_cases hpre : t ≤ 1 / ε
  · have hT : 0 ≤ 1 / ε := by positivity
    have hscale : ε ^ 2 * (1 / ε) ^ 2 ≤ 1 := by field_simp; norm_num
    have hp := equation30_positive (sq_nonneg ε) (by nlinarith : ε ^ 2 ≤ 1 / 2)
      hT hscale (fun s hs => hV s hs.1) (fun s hs => hflux s hs.1) hV0 hV₁0 t ⟨htpos.le, hpre⟩
    have hu := equation30_log_derivative_upper (sq_nonneg ε) (by nlinarith : ε ^ 2 ≤ 1 / 2)
      hT hscale (fun s hs => hV s hs.1) (fun s hs => hflux s hs.1) hV0 hV₁0 t ⟨htpos, hpre⟩
    have hnonneg : 0 ≤ V₁ t / V t := div_nonneg hp.2 hVp.le
    rw [abs_of_nonneg hnonneg]
    have hinv : 1 / t ≤ 1 := (div_le_one htpos).mpr ht
    linarith
  · have hεt : 1 ≤ ε * t := by
      have hh := (div_le_iff₀ hε).mp (le_of_not_ge hpre)
      nlinarith only [hh]
    let y := 1 / (ε * t)
    have hy : 0 < y := by dsimp [y]; positivity
    have hy1 : y ≤ 1 := by dsimp [y]; exact (div_le_one (by positivity)).mpr hεt
    have harg : y⁻¹ / ε = t := by dsimp [y]; rw [one_div, inv_inv]; field_simp
    have hz := equation30_inverted_riccati_range hε hεsmall hV hflux hV0 hV₁0 y hy hy1
    have hid := inverted_logarithmic_identity (V₁ := V₁) hεne (ne_of_gt hy)
      (show V (y⁻¹ / ε) ≠ 0 by rw [harg]; exact ne_of_gt hVp)
    rw [harg] at hid
    let z := -ε * invertedScalarDeriv ε V V₁ y / invertedScalar ε V y
    have hz0 : 0 ≤ z := hz.1
    have hz4 : z ≤ 4 := hz.2
    have hy2 : y ^ 2 ≤ 1 := by nlinarith only [hy.le, hy1]
    have hmul := mul_le_mul_of_nonneg_left hz4 (sq_nonneg y)
    have hepsy : 0 ≤ ε * y := mul_nonneg hε.le hy.le
    have hepsyUpper : ε * y ≤ 1 := by nlinarith only [hε, hεsmall, hy.le, hy1]
    have hzmul : 0 ≤ y ^ 2 * z := mul_nonneg (sq_nonneg y) hz0
    apply abs_le.mpr
    dsimp [z] at hmul hzmul
    constructor <;> nlinarith only [hid, hmul, hepsy, hepsyUpper, hzmul, hy2]

/-- The ideal pressure numerator has the sign required for the next-frame
construction, throughout the forward evolution. -/
theorem equation30_ideal_numerator_positive
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ t, 0 ≤ t → ε ^ 2 * V t ≤
      (ε ^ 2 * t ^ 2 + ε ^ 2) * V t + 2 * ε ^ 2 * t * V₁ t := by
  intro t ht
  have hVp := equation30_global_positive hε hεsmall hV hflux hV0 hV₁0 t ht
  have hεne : ε ≠ 0 := ne_of_gt hε
  by_cases hpre : t ≤ 1 / ε
  · have hT : 0 ≤ 1 / ε := by positivity
    have hscale : ε ^ 2 * (1 / ε) ^ 2 ≤ 1 := by field_simp; norm_num
    have hp := equation30_positive (sq_nonneg ε) (by nlinarith : ε ^ 2 ≤ 1 / 2)
      hT hscale (fun s hs => hV s hs.1) (fun s hs => hflux s hs.1) hV0 hV₁0 t ⟨ht, hpre⟩
    have h₁ := mul_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg t)) hVp.le
    have h₂ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * ε ^ 2) ht) hp.2
    nlinarith only [h₁, h₂]
  · have hpost : 1 / ε ≤ t := le_of_not_ge hpre
    have hposit := equation30_post_inversion_positive_derivative hε hεsmall hV hflux hV0 hV₁0 t hpost
    have hεt : 1 ≤ ε * t := by
      have hh := (div_le_iff₀ hε).mp hpost
      nlinarith only [hh]
    have hεt2 : 1 ≤ ε ^ 2 * t ^ 2 := by nlinarith only [hεt]
    have hε2 : 2 * ε ^ 2 ≤ 1 := by nlinarith only [hε, hεsmall]
    have h₁ := mul_nonneg (show 0 ≤ ε ^ 2 * t ^ 2 - 2 * ε ^ 2 by linarith) hVp.le
    have h₂ := mul_nonneg (by positivity : 0 ≤ 2 * ε ^ 2) hposit.le
    nlinarith only [h₁, h₂]

/-- Relative control of both components gives positivity and control of
the logarithmic ratio without dividing by an uncontrolled quantity. -/
theorem relative_state_error_consequences
    {U V Z Z₁ η : ℝ} (hZ : 0 < Z) (hη : 0 ≤ η) (hηsmall : η ≤ 1 / 2)
    (herror : |V - Z| + |U + Z₁| ≤ η * Z) (hslope : |Z₁ / Z| ≤ 4) :
    0 < V ∧ |V / Z - 1| ≤ η ∧ |U / V + Z₁ / Z| ≤ 10 * η := by
  have hVerror : |V - Z| ≤ η * Z := by linarith [abs_nonneg (U + Z₁)]
  have hUerror : |U + Z₁| ≤ η * Z := by linarith [abs_nonneg (V - Z)]
  have hVlower : Z / 2 ≤ V := by
    have hh := (abs_le.mp hVerror).1
    have hm := mul_le_mul_of_nonneg_right hηsmall hZ.le
    nlinarith only [hh, hm]
  have hVp : 0 < V := by linarith only [hZ, hVlower]
  have hZne : Z ≠ 0 := ne_of_gt hZ
  have hVne : V ≠ 0 := ne_of_gt hVp
  have hZ₁abs : |Z₁| ≤ 4 * Z := by
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ] at hslope
    exact hslope
  refine ⟨hVp, ?_, ?_⟩
  · have hid : V / Z - 1 = (V - Z) / Z := by field_simp
    rw [hid, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    exact hVerror
  · have hnum : |U * Z + Z₁ * V| ≤ 5 * η * Z ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_right hUerror hZ.le
      have h₂ := mul_le_mul hZ₁abs hVerror (abs_nonneg _) (by positivity : 0 ≤ 4 * Z)
      have ht := abs_add_le ((U + Z₁) * Z) (Z₁ * (V - Z))
      rw [abs_mul, abs_mul, abs_of_pos hZ] at ht
      have hid : (U + Z₁) * Z + Z₁ * (V - Z) = U * Z + Z₁ * V := by ring
      rw [hid] at ht
      nlinarith only [ht, h₁, h₂]
    have hid : U / V + Z₁ / Z = (U * Z + Z₁ * V) / (V * Z) := by field_simp
    rw [hid, abs_div, abs_of_pos (mul_pos hVp hZ), div_le_iff₀ (mul_pos hVp hZ)]
    have hm := mul_le_mul_of_nonneg_right hVlower (by positivity : 0 ≤ 10 * η * Z)
    nlinarith only [hnum, hm]

/-- Stability relative to the growing primary solution, with constants
independent of its nonnegative initial slope. -/
theorem equation30_relative_state_consequences
    {ε lam δ t U V : ℝ} {F F₁ Z Z₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hlam : 0 ≤ lam) (ht : 1 ≤ t)
    (hδ : 0 ≤ δ) (hsmall : 4 * exp 6 * δ ≤ 1)
    (hF : ∀ t, 0 ≤ t → HasDerivAt F (F₁ t) t)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxF : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * F₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * F t) t)
    (hfluxZ : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam)
    (herror : |V - Z t| + |U + Z₁ t| ≤ δ * (1 + lam) * F t) :
    0 < V ∧ |V / Z t - 1| ≤ 2 * exp 6 * δ ∧
      |U / V + Z₁ t / Z t| ≤ 20 * exp 6 * δ := by
  have hZ₁0pos : 0 ≤ Z₁ 0 := by rw [hZ₁0]; exact hlam
  have hZpos := equation30_global_positive hε hεsmall hZ hfluxZ hZ0 hZ₁0pos t (by linarith)
  have hlower := equation30_slope_uniform_lower hε hεsmall hlam hF hZ hfluxF hfluxZ
    hF0 hF₁0 hZ0 hZ₁0 t ht
  have hslope := equation30_primary_logderivative_bound hε hεsmall hZ hfluxZ hZ0 hZ₁0pos t ht
  have hη : 0 ≤ 2 * exp 6 * δ := by positivity
  have hηsmall : 2 * exp 6 * δ ≤ 1 / 2 := by nlinarith only [hsmall]
  have hrelative : |V - Z t| + |U + Z₁ t| ≤ (2 * exp 6 * δ) * Z t := by
    calc
      |V - Z t| + |U + Z₁ t| ≤ δ * (1 + lam) * F t := herror
      _ = (2 * exp 6 * δ) * (((1 + lam) / (2 * exp 6)) * F t) := by field_simp
      _ ≤ (2 * exp 6 * δ) * Z t := mul_le_mul_of_nonneg_left hlower hη
  obtain ⟨hv, hratio, hs⟩ := relative_state_error_consequences hZpos hη hηsmall hrelative hslope
  refine ⟨hv, hratio, ?_⟩
  nlinarith only [hs]

/-- Division of the pressure-numerator error is safe once positivity and
the logarithmic-ratio bounds have been derived. -/
theorem pressure_ratio_error
    {Θ η j P₀ Q₀ β U V r₀ J : ℝ}
    (hΘ : 1 ≤ Θ) (_hη : 0 ≤ η) (hηsmall : η ≤ 1 / 2) (hj : 0 ≤ j)
    (hV : 0 < V) (hQ₀ : |Q₀| ≤ 2 * Θ ^ 2) (hr₀ : |r₀| ≤ 4)
    (hr : |U / V - r₀| ≤ 10 * η)
    (hJ : |J - ((P₀ + β) * V + Q₀ * U)| ≤ j * (|U| + |V|)) :
    |J / V - (P₀ + β + Q₀ * r₀)| ≤ 10 * j + 20 * Θ ^ 2 * η := by
  have hVne : V ≠ 0 := ne_of_gt hV
  have hrabs : |U / V| ≤ 9 := by
    have hh := abs_add_le (U / V - r₀) r₀
    have hid : U / V - r₀ + r₀ = U / V := by ring
    rw [hid] at hh
    nlinarith only [hh, hr, hr₀, hηsmall]
  have hUabs : |U| ≤ 9 * V := by
    rw [abs_div, abs_of_pos hV, div_le_iff₀ hV] at hrabs
    exact hrabs
  have hJdiv : |(J - ((P₀ + β) * V + Q₀ * U)) / V| ≤ 10 * j := by
    rw [abs_div, abs_of_pos hV, div_le_iff₀ hV]
    rw [abs_of_pos hV] at hJ
    have hm := mul_le_mul_of_nonneg_left hUabs hj
    nlinarith only [hJ, hm]
  have hQerr : |Q₀ * (U / V - r₀)| ≤ 20 * Θ ^ 2 * η := by
    rw [abs_mul]
    have hh := mul_le_mul hQ₀ hr (abs_nonneg _) (by positivity : 0 ≤ 2 * Θ ^ 2)
    nlinarith only [hh]
  have hid : J / V - (P₀ + β + Q₀ * r₀) =
      (J - ((P₀ + β) * V + Q₀ * U)) / V + Q₀ * (U / V - r₀) := by field_simp; ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add hJdiv hQerr)

/-- The actual pressure numerator preserves the required positive sign
under the quantitatively derived relative state error. -/
theorem equation30_pressure_sign_stable
    {ε Θ t η j U V J : ℝ} {Z Z₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ) (ht : 1 ≤ t) (htΘ : t ≤ Θ)
    (hη : 0 ≤ η) (hηsmall : η ≤ 1 / 2) (hj : 0 ≤ j)
    (hsmall : 10 * j + 20 * Θ ^ 2 * η ≤ ε ^ 2 / 2)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (herror : |V - Z t| + |U + Z₁ t| ≤ η * Z t)
    (hJ : |J - ((ε ^ 2 * t ^ 2 + ε ^ 2) * V + (-2 * ε ^ 2 * t) * U)| ≤
      j * (|U| + |V|)) :
    0 < V ∧ ε ^ 2 / 2 ≤ J / V ∧ 0 < J := by
  have ht0 : 0 ≤ t := by linarith
  have hZpos := equation30_global_positive hε hεsmall hZ hfluxZ hZ0 hZ₁0 t ht0
  have hslope := equation30_primary_logderivative_bound hε hεsmall hZ hfluxZ hZ0 hZ₁0 t ht
  obtain ⟨hVp, _, hr⟩ := relative_state_error_consequences hZpos hη hηsmall herror hslope
  have hQ₀ : |-2 * ε ^ 2 * t| ≤ 2 * Θ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg ht0]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have he2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hεsmall]
    have htTheta2 : t ≤ Θ ^ 2 := by nlinarith only [htΘ, hΘ]
    have hm := mul_le_mul_of_nonneg_right he2 ht0
    nlinarith only [hm, htTheta2]
  have hr₀ : |-Z₁ t / Z t| ≤ 4 := by simpa only [neg_div, abs_neg] using hslope
  have hr' : |U / V - (-Z₁ t / Z t)| ≤ 10 * η := by simpa only [neg_div, sub_neg_eq_add] using hr
  have hpressure := pressure_ratio_error hΘ hη hηsmall hj hVp hQ₀ hr₀ hr' hJ
  have hideal := equation30_ideal_numerator_positive hε hεsmall hZ hfluxZ hZ0 hZ₁0 t ht0
  have hidealRatio : ε ^ 2 ≤ ε ^ 2 * t ^ 2 + ε ^ 2 + (-2 * ε ^ 2 * t) * (-Z₁ t / Z t) := by
    apply (mul_le_mul_iff_right₀ hZpos).mp
    have hZne : Z t ≠ 0 := ne_of_gt hZpos
    have hid : (ε ^ 2 * t ^ 2 + ε ^ 2 + (-2 * ε ^ 2 * t) * (-Z₁ t / Z t)) * Z t =
        (ε ^ 2 * t ^ 2 + ε ^ 2) * Z t + 2 * ε ^ 2 * t * Z₁ t := by field_simp
    nlinarith only [hideal, hid]
  have hJlower : ε ^ 2 / 2 ≤ J / V := by
    have hh := (abs_le.mp hpressure).1
    nlinarith only [hh, hidealRatio, hsmall]
  have hJpositive : 0 < J := by
    have hratioPos : 0 < J / V := lt_of_lt_of_le (by positivity : 0 < ε ^ 2 / 2) hJlower
    exact (div_pos_iff.mp hratioPos).resolve_right (by intro hh; linarith [hh.2]) |>.1
  exact ⟨hVp, hJlower, hJpositive⟩

/-- The third normalized velocity ratio follows from orthogonality and
the already controlled ray and first velocity ratio. -/
theorem third_ratio_error
    {Θ ρ η P Q N P₀ Q₀ r r₀ : ℝ}
    (hΘ : 1 ≤ Θ) (hρ : 0 ≤ ρ) (hρsmall : ρ ≤ 1 / 2)
    (hη : 0 ≤ η) (hηsmall : η ≤ 1 / 2)
    (hP₀ : |P₀| ≤ Θ ^ 2) (hQ₀ : |Q₀| ≤ 2 * Θ ^ 2)
    (hP : |P - P₀| ≤ ρ) (hQ : |Q - Q₀| ≤ ρ) (hN : |N - 1| ≤ ρ)
    (hr₀ : |r₀| ≤ 4) (hr : |r - r₀| ≤ 10 * η) :
    |r| ≤ 9 ∧ |-(P₀ * r₀ + Q₀)| ≤ 6 * Θ ^ 2 ∧
      |velocityThird P Q N r 1| ≤ 60 * Θ ^ 2 ∧
      |velocityThird P Q N r 1 - (-(P₀ * r₀ + Q₀))| ≤ (32 * ρ + 20 * η) * Θ ^ 2 := by
  have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
  have hrabs : |r| ≤ 9 := by
    have hh := abs_add_le (r - r₀) r₀
    have hid : r - r₀ + r₀ = r := by ring
    rw [hid] at hh
    nlinarith only [hh, hr, hr₀, hηsmall]
  have hw₀ : |-(P₀ * r₀ + Q₀)| ≤ 6 * Θ ^ 2 := by
    rw [abs_neg]
    have hh := abs_add_le (P₀ * r₀) Q₀
    rw [abs_mul] at hh
    have hm := mul_le_mul hP₀ hr₀ (abs_nonneg _) (sq_nonneg Θ)
    nlinarith only [hh, hm, hQ₀]
  obtain ⟨hn, _, _, _, hw, _, _⟩ :=
    ray_geometric_bounds (ε := 0) (U := r) (V := 1) hΘ hρ hρsmall hP₀ hQ₀ hP hQ hN
  have hwabs : |velocityThird P Q N r 1| ≤ 60 * Θ ^ 2 := by
    norm_num only [abs_one] at hw
    have hm := mul_le_mul_of_nonneg_left hrabs (by positivity : 0 ≤ 6 * Θ ^ 2)
    nlinarith only [hw, hm]
  have hNpos : 0 < N := by linarith only [hn]
  have hNne : N ≠ 0 := ne_of_gt hNpos
  let w₀ := -(P₀ * r₀ + Q₀)
  have hPr := abs_product_difference hP hr hP₀ hrabs
  have hNw : |(N - 1) * w₀| ≤ 6 * ρ * Θ ^ 2 := by
    rw [abs_mul]
    have hh := mul_le_mul hN hw₀ (abs_nonneg _) hρ
    nlinarith only [hh]
  have hsum : |(P * r - P₀ * r₀) + (Q - Q₀) + (N - 1) * w₀| ≤
      (16 * ρ + 10 * η) * Θ ^ 2 := by
    have h₁ := abs_add_le (P * r - P₀ * r₀) (Q - Q₀)
    have h₂ := abs_add_le ((P * r - P₀ * r₀) + (Q - Q₀)) ((N - 1) * w₀)
    have hm := mul_le_mul_of_nonneg_left hΘ2 (by positivity : 0 ≤ 10 * ρ)
    nlinarith only [h₁, h₂, hPr, hQ, hNw, hm]
  refine ⟨hrabs, hw₀, hwabs, ?_⟩
  have hid : velocityThird P Q N r 1 - w₀ =
      -((P * r - P₀ * r₀) + (Q - Q₀) + (N - 1) * w₀) / N := by
    dsimp [velocityThird, w₀]
    field_simp
    ring
  change |velocityThird P Q N r 1 - w₀| ≤ _
  rw [hid, abs_div, abs_neg, abs_of_pos hNpos, div_le_iff₀ hNpos]
  have hm := mul_le_mul_of_nonneg_left hn
    (by positivity : 0 ≤ (32 * ρ + 20 * η) * Θ ^ 2)
  nlinarith only [hsum, hm]

/-- A normalized parent-gradient row applied to the velocity ratios. -/
def rowAction (A : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (r w : ℝ) : ℝ :=
  A i 0 * r + A i 1 + A i 2 * w

/-- Rowwise control of the normalized parent action on the new velocity. -/
theorem normalized_action_error
    {Θ e β r w : ℝ} {A : Fin 3 → Fin 3 → ℝ}
    (hΘ : 1 ≤ Θ) (he : 0 ≤ e) (hr : |r| ≤ 9) (hw : |w| ≤ 60 * Θ ^ 2)
    (hA : ∀ i j, |A i j - idealVelocityEntry β i j| ≤ e) :
    |rowAction A 0 r w - 1| ≤ 70 * e * Θ ^ 2 ∧
    |rowAction A 1 r w - r| ≤ 70 * e * Θ ^ 2 ∧
    |rowAction A 2 r w - β| ≤ 70 * e * Θ ^ 2 := by
  have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
  have hnorm : norm3 r 1 w ≤ 70 * Θ ^ 2 := by
    unfold norm3
    norm_num only [abs_one]
    nlinarith only [hr, hw, hΘ2]
  have hrow : ∀ i, |(A i 0 - idealVelocityEntry β i 0) * r +
      (A i 1 - idealVelocityEntry β i 1) * 1 + (A i 2 - idealVelocityEntry β i 2) * w| ≤
      70 * e * Θ ^ 2 := by
    intro i
    have hh := three_term_bound (p := r) (q := 1) (n := w) (hA i 0) (hA i 1) (hA i 2)
    have hm := mul_le_mul_of_nonneg_left hnorm he
    nlinarith only [hh, hm]
  have h0 := hrow 0
  have h1 := hrow 1
  have h2 := hrow 2
  norm_num [idealVelocityEntry, Fin.ext_iff] at h0 h1 h2
  constructor
  · convert! h0 using 1
    unfold rowAction
    congr 1
    ring
  constructor
  · convert! h1 using 1
    unfold rowAction
    congr 1
    ring
  · convert! h2 using 1
    unfold rowAction
    congr 1
    ring

/-- The cross-product numerator for the next normalized coupling.
The middle argument `Tq` denotes ε times the physical middle component. -/
def frameCrossNumerator (ε P Q N r w Tp Tq Tn : ℝ) : ℝ :=
  (-N + ε ^ 2 * Q * w) * Tp + (N * r - P * w) * Tq + (P - ε ^ 2 * Q * r) * Tn

/-- The ideal next-frame cross numerator in original scalar coordinates. -/
def idealCrossNumerator (β P Q r : ℝ) : ℝ :=
  -1 + β * P + (1 + P ^ 2) * r ^ 2 + P * Q * r

/-- Quantitative stability of the exact cross-product numerator. -/
theorem frame_cross_numerator_error
    {Θ ρ η σ ε β P Q N P₀ Q₀ r r₀ w Tp Tq Tn : ℝ}
    (hΘ : 1 ≤ Θ) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hσ : 0 ≤ σ)
    (hP₀ : |P₀| ≤ Θ ^ 2) (hP : |P - P₀| ≤ ρ) (hQ : |Q| ≤ 3 * Θ ^ 2)
    (hN : |N - 1| ≤ ρ) (hr₀ : |r₀| ≤ 4) (hrabs : |r| ≤ 9)
    (hr : |r - r₀| ≤ 10 * η) (hwabs : |w| ≤ 60 * Θ ^ 2)
    (hw₀ : |-(P₀ * r₀ + Q₀)| ≤ 6 * Θ ^ 2)
    (hw : |w - (-(P₀ * r₀ + Q₀))| ≤ (32 * ρ + 20 * η) * Θ ^ 2)
    (hTp : |Tp - 1| ≤ σ) (hTq : |Tq - r₀| ≤ σ + 10 * η) (hTn : |Tn - β| ≤ σ)
    (hTpabs : |Tp| ≤ 2) (hTqabs : |Tq| ≤ 10) (hTnabs : |Tn| ≤ 2) :
    |frameCrossNumerator ε P Q N r w Tp Tq Tn - idealCrossNumerator β P₀ Q₀ r₀| ≤
      (1100 * ρ + 400 * η + 12 * σ + 500 * ε ^ 2) * Θ ^ 4 := by
  have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
  have hΘ4 : 1 ≤ Θ ^ 4 := one_le_pow₀ hΘ
  have h24 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ hΘ (by decide)
  let w₀ := -(P₀ * r₀ + Q₀)
  let c₀ := -N + ε ^ 2 * Q * w
  let c₁ := N * r - P * w
  let c₂ := P - ε ^ 2 * Q * r
  let c₁₀ := r₀ - P₀ * w₀
  have hQw : |ε ^ 2 * Q * w| ≤ 180 * ε ^ 2 * Θ ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have hh := mul_le_mul hQ hwabs (abs_nonneg _) (by positivity : 0 ≤ 3 * Θ ^ 2)
    have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg ε)
    nlinarith only [hm]
  have hQr : |ε ^ 2 * Q * r| ≤ 27 * ε ^ 2 * Θ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have hh := mul_le_mul hQ hrabs (abs_nonneg _) (by positivity : 0 ≤ 3 * Θ ^ 2)
    have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg ε)
    nlinarith only [hm]
  have hc₀ : |c₀ - (-1)| ≤ ρ + 180 * ε ^ 2 * Θ ^ 4 := by
    have hh := abs_add_le (-(N - 1)) (ε ^ 2 * Q * w)
    rw [abs_neg] at hh
    have hid : c₀ - (-1) = -(N - 1) + ε ^ 2 * Q * w := by dsimp [c₀]; ring
    rw [hid]
    linarith only [hh, hN, hQw]
  have hc₂ : |c₂ - P₀| ≤ ρ + 27 * ε ^ 2 * Θ ^ 2 := by
    have hh := abs_add_le (P - P₀) (-(ε ^ 2 * Q * r))
    rw [abs_neg] at hh
    have hid : c₂ - P₀ = (P - P₀) + -(ε ^ 2 * Q * r) := by dsimp [c₂]; ring
    rw [hid]
    linarith only [hh, hP, hQr]
  have hNr := abs_product_difference hN hr (by norm_num : |(1 : ℝ)| ≤ 1) hrabs
  have hPw := abs_product_difference hP hw hP₀ hwabs
  have hc₁ : |c₁ - c₁₀| ≤ (101 * ρ + 30 * η) * Θ ^ 4 := by
    have hh := abs_add_le (N * r - r₀) (-(P * w - P₀ * w₀))
    rw [abs_neg] at hh
    have hid : c₁ - c₁₀ = (N * r - r₀) + -(P * w - P₀ * w₀) := by dsimp [c₁, c₁₀]; ring
    rw [hid]
    have hm₁ := mul_le_mul_of_nonneg_left hΘ4 (by positivity : 0 ≤ 9 * ρ)
    have hm₂ := mul_le_mul_of_nonneg_left h24 (by positivity : 0 ≤ 60 * ρ)
    have hm₃ := mul_le_mul_of_nonneg_left hΘ4 (by positivity : 0 ≤ 10 * η)
    norm_num only [one_mul] at hNr
    nlinarith only [hh, hNr, hPw, hm₁, hm₂, hm₃]
  have hc₁₀ : |c₁₀| ≤ 10 * Θ ^ 4 := by
    have hh := abs_add_le r₀ (-(P₀ * w₀))
    rw [abs_neg, abs_mul] at hh
    have hm := mul_le_mul hP₀ hw₀ (abs_nonneg _) (sq_nonneg Θ)
    change |r₀ - P₀ * w₀| ≤ _
    have hid : r₀ + -(P₀ * w₀) = r₀ - P₀ * w₀ := by ring
    rw [hid] at hh
    nlinarith only [hh, hr₀, hm, hΘ4]
  have hS₀ := abs_product_difference hc₀ hTp (by norm_num : |(-1 : ℝ)| ≤ 1) hTpabs
  have hS₁ := abs_product_difference hc₁ hTq hc₁₀ hTqabs
  have hS₂ := abs_product_difference hc₂ hTn hP₀ hTnabs
  have hsum := abs_add_le (c₀ * Tp - (-1) * 1) (c₁ * Tq - c₁₀ * r₀)
  have hsum' := abs_add_le ((c₀ * Tp - (-1) * 1) + (c₁ * Tq - c₁₀ * r₀))
    (c₂ * Tn - P₀ * β)
  have hid : frameCrossNumerator ε P Q N r w Tp Tq Tn - idealCrossNumerator β P₀ Q₀ r₀ =
      (c₀ * Tp - (-1) * 1) + (c₁ * Tq - c₁₀ * r₀) + (c₂ * Tn - P₀ * β) := by
    dsimp [frameCrossNumerator, idealCrossNumerator, c₀, c₁, c₂, c₁₀, w₀]
    ring
  rw [hid]
  have hmρ := mul_le_mul_of_nonneg_left hΘ4 (by positivity : 0 ≤ 4 * ρ)
  have hmσ := mul_le_mul_of_nonneg_left hΘ4 hσ
  have hmσ2 := mul_le_mul_of_nonneg_left h24 hσ
  have hmε := mul_le_mul_of_nonneg_left h24 (by positivity : 0 ≤ 54 * ε ^ 2)
  have hpρ : 0 ≤ 86 * ρ * Θ ^ 4 := by positivity
  have hpε : 0 ≤ 86 * ε ^ 2 * Θ ^ 4 := by positivity
  nlinarith only [hsum, hsum', hS₀, hS₁, hS₂, hmρ, hmσ, hmσ2, hmε, hpρ, hpε]

/-- The cross numerator bound with every velocity-ratio and parent-action
estimate derived from ray, state, and matrix coefficient errors. -/
theorem frame_cross_error_from_matrix
    {Θ ρ η e ε β P Q N P₀ Q₀ r r₀ : ℝ} {A : Fin 3 → Fin 3 → ℝ}
    (hΘ : 1 ≤ Θ) (hρ : 0 ≤ ρ) (hρsmall : ρ ≤ 1 / 2)
    (hη : 0 ≤ η) (hηsmall : η ≤ 1 / 2) (he : 0 ≤ e)
    (hsmall : 70 * e * Θ ^ 2 ≤ 1) (hβ : |β| ≤ 1)
    (hP₀ : |P₀| ≤ Θ ^ 2) (hQ₀ : |Q₀| ≤ 2 * Θ ^ 2)
    (hP : |P - P₀| ≤ ρ) (hQ : |Q - Q₀| ≤ ρ) (hN : |N - 1| ≤ ρ)
    (hr₀ : |r₀| ≤ 4) (hr : |r - r₀| ≤ 10 * η)
    (hA : ∀ i j, |A i j - idealVelocityEntry β i j| ≤ e) :
    let w := velocityThird P Q N r 1
    |frameCrossNumerator ε P Q N r w (rowAction A 0 r w) (rowAction A 1 r w) (rowAction A 2 r w) -
      idealCrossNumerator β P₀ Q₀ r₀| ≤
        (1100 * ρ + 400 * η + 840 * e * Θ ^ 2 + 500 * ε ^ 2) * Θ ^ 4 := by
  let w := velocityThird P Q N r 1
  obtain ⟨hrabs, hw₀, hwabs, hw⟩ := third_ratio_error hΘ hρ hρsmall hη hηsmall
    hP₀ hQ₀ hP hQ hN hr₀ hr
  obtain ⟨hTp, hTq, hTn⟩ := normalized_action_error hΘ he hrabs hwabs hA
  have hTq' : |rowAction A 1 r w - r₀| ≤ 70 * e * Θ ^ 2 + 10 * η := by
    have hh := abs_add_le (rowAction A 1 r w - r) (r - r₀)
    have hid : rowAction A 1 r w - r + (r - r₀) = rowAction A 1 r w - r₀ := by ring
    rw [hid] at hh
    linarith only [hh, hTq, hr]
  have hTpabs : |rowAction A 0 r w| ≤ 2 := by
    have hh := abs_add_le (rowAction A 0 r w - 1) 1
    norm_num at hh
    linarith only [hh, hTp, hsmall]
  have hTqabs : |rowAction A 1 r w| ≤ 10 := by
    have hh := abs_add_le (rowAction A 1 r w - r) r
    have hid : rowAction A 1 r w - r + r = rowAction A 1 r w := by ring
    rw [hid] at hh
    linarith only [hh, hTq, hsmall, hrabs]
  have hTnabs : |rowAction A 2 r w| ≤ 2 := by
    have hh := abs_add_le (rowAction A 2 r w - β) β
    have hid : rowAction A 2 r w - β + β = rowAction A 2 r w := by ring
    rw [hid] at hh
    linarith only [hh, hTn, hsmall, hβ]
  have hQabs : |Q| ≤ 3 * Θ ^ 2 := by
    have hh := abs_add_le (Q - Q₀) Q₀
    have hid : Q - Q₀ + Q₀ = Q := by ring
    rw [hid] at hh
    have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
    linarith only [hh, hQ, hQ₀, hρsmall, hΘ2]
  have hh := frame_cross_numerator_error (ε := ε) hΘ hρ hη
    (by positivity : 0 ≤ 70 * e * Θ ^ 2) hP₀ hP hQabs hN hr₀ hrabs hr hwabs hw₀ hw
    hTp hTq' hTn hTpabs hTqabs hTnabs
  dsimp only
  nlinarith only [hh]

/-- Squared norm of the normalized velocity direction. -/
def velocityDirectionNormSq (ε r w : ℝ) : ℝ := 1 + ε ^ 2 * (r ^ 2 + w ^ 2)

theorem velocity_direction_norm_bound
    {Θ ε r w : ℝ} (hΘ : 1 ≤ Θ) (hr : |r| ≤ 9) (hw : |w| ≤ 60 * Θ ^ 2) :
    1 ≤ velocityDirectionNormSq ε r w ∧
      velocityDirectionNormSq ε r w - 1 ≤ 3681 * ε ^ 2 * Θ ^ 4 := by
  have hΘ4 : 1 ≤ Θ ^ 4 := one_le_pow₀ hΘ
  have hr2 : r ^ 2 ≤ 81 := by
    have hh := (sq_le_sq₀ (abs_nonneg r) (by norm_num : (0 : ℝ) ≤ 9)).mpr hr
    rw [sq_abs] at hh
    norm_num at hh
    exact hh
  have hw2 : w ^ 2 ≤ 3600 * Θ ^ 4 := by
    have hh := (sq_le_sq₀ (abs_nonneg w) (by positivity : 0 ≤ 60 * Θ ^ 2)).mpr hw
    rw [sq_abs] at hh
    nlinarith only [hh]
  have hsum : r ^ 2 + w ^ 2 ≤ 3681 * Θ ^ 4 := by nlinarith only [hr2, hw2, hΘ4]
  have hm := mul_le_mul_of_nonneg_left hsum (sq_nonneg ε)
  unfold velocityDirectionNormSq
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg ε) (add_nonneg (sq_nonneg r) (sq_nonneg w))]
  · nlinarith only [hm]

end EulerPacketFrameStability

end

section

open Set

namespace EulerPacketFrameRenewal

open Real EulerPacketGrowth EulerPacketRay EulerPacketBridge EulerPacketFrameStability

/-- Square-root normalization preserves an error from the unit value. -/
theorem sqrt_unit_error
    {E d : ℝ} (hE : 1 ≤ E) (herror : E - 1 ≤ d) (hd : d ≤ 1) :
    1 ≤ sqrt E ∧ sqrt E ≤ 2 ∧ |sqrt E - 1| ≤ d := by
  have hs : 1 ≤ sqrt E := Real.one_le_sqrt.mpr hE
  have hself : sqrt E ≤ E := Real.sqrt_le_self_iff.mpr (Or.inr hE)
  refine ⟨hs, by linarith, ?_⟩
  rw [abs_of_nonneg (by linarith : 0 ≤ sqrt E - 1)]
  linarith

/-- The ray square root is uniformly stable away from zero. -/
theorem sqrt_ray_error
    {D D₀ d : ℝ} (hD : 1 / 4 ≤ D) (hD₀ : 1 ≤ D₀) (herror : |D - D₀| ≤ d) :
    1 / 2 ≤ sqrt D ∧ |sqrt D - sqrt D₀| ≤ d := by
  have hD0 : 0 ≤ D := by linarith
  have hD₀0 : 0 ≤ D₀ := by linarith
  have hsq := sq_sqrt hD0
  have hsq₀ := sq_sqrt hD₀0
  have hs0 := sqrt_nonneg D
  have hs₀ : 1 ≤ sqrt D₀ := Real.one_le_sqrt.mpr hD₀
  have hsum : 1 ≤ sqrt D + sqrt D₀ := by linarith
  have hid : (sqrt D - sqrt D₀) * (sqrt D + sqrt D₀) = D - D₀ := by nlinarith only [hsq, hsq₀]
  have hh : |sqrt D - sqrt D₀| * (sqrt D + sqrt D₀) ≤ d := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ sqrt D + sqrt D₀), ← abs_mul, hid]
    exact herror
  have hm := mul_le_mul_of_nonneg_left hsum (abs_nonneg (sqrt D - sqrt D₀))
  constructor <;> nlinarith only [hD, hsq, hs0, hh, hm]

/-- Stability of the next-frame expansion coefficient under perturbation
of the pressure numerator and both normalization factors. -/
theorem expansion_quotient_error
    {D D₀ E J J₀ dD dE dJ M aerr : ℝ}
    (hD : 1 / 4 ≤ D) (hD₀ : 1 ≤ D₀) (hE : 1 ≤ E)
    (hDE : |D - D₀| ≤ dD) (hEE : E - 1 ≤ dE) (hdE : dE ≤ 1)
    (hJE : |J - J₀| ≤ dJ) (hJ₀ : |J₀| ≤ M) (hroot : sqrt D₀ ≤ M)
    (hideal : |J₀ / sqrt D₀ - 1| ≤ aerr) :
    |J / (sqrt D * sqrt E) - 1| ≤
      aerr + 4 * dJ + 4 * M * (2 * dD + M * dE) := by
  obtain ⟨hrootD, hrootDiff⟩ := sqrt_ray_error hD hD₀ hDE
  obtain ⟨hrootE, hrootE2, hrootEE⟩ := sqrt_unit_error hE hEE hdE
  have hrootD₀ : 1 ≤ sqrt D₀ := Real.one_le_sqrt.mpr hD₀
  have hM : 0 ≤ M := (abs_nonneg _).trans hJ₀
  have hden : 1 / 4 ≤ sqrt D * sqrt E := by
    have hh := mul_le_mul hrootD hrootE (by norm_num : (0 : ℝ) ≤ 1) (sqrt_nonneg D)
    nlinarith only [hh]
  have hdenDiff : |sqrt D * sqrt E - sqrt D₀| ≤ 2 * dD + M * dE := by
    have hh := abs_product_difference hrootDiff hrootEE
      (show |sqrt D₀| ≤ M by rw [abs_of_nonneg (sqrt_nonneg D₀)]; exact hroot)
      (show |sqrt E| ≤ 2 by rw [abs_of_nonneg (sqrt_nonneg E)]; exact hrootE2)
    simpa only [mul_one, mul_comm dD 2] using hh
  have hdiff := quotient_difference_bound hden hrootD₀ hJE hJ₀ hdenDiff
  have ht := abs_add_le (J / (sqrt D * sqrt E) - J₀ / sqrt D₀) (J₀ / sqrt D₀ - 1)
  have hid : J / (sqrt D * sqrt E) - J₀ / sqrt D₀ + (J₀ / sqrt D₀ - 1) =
      J / (sqrt D * sqrt E) - 1 := by ring
  rw [hid] at ht
  nlinarith only [ht, hdiff, hideal]

/-- Quotient stability when the reference denominator is at least one half. -/
theorem quotient_error_half_denominator
    {a a₀ b b₀ da db M : ℝ}
    (hb : 1 / 4 ≤ b) (hb₀ : 1 / 2 ≤ b₀)
    (ha : |a - a₀| ≤ da) (ha₀ : |a₀| ≤ M) (hbb : |b - b₀| ≤ db) :
    |a / b - a₀ / b₀| ≤ 8 * da + 16 * M * db := by
  have ha2 : |2 * a - 2 * a₀| ≤ 2 * da := by
    have hid : 2 * a - 2 * a₀ = 2 * (a - a₀) := by ring
    rw [hid, abs_mul]
    norm_num
    linarith only [ha]
  have ha₀2 : |2 * a₀| ≤ 2 * M := by rw [abs_mul]; norm_num; linarith only [ha₀]
  have hb2 : |2 * b - 2 * b₀| ≤ 2 * db := by
    have hid : 2 * b - 2 * b₀ = 2 * (b - b₀) := by ring
    rw [hid, abs_mul]
    norm_num
    linarith only [hbb]
  have hh := quotient_difference_bound (show (1 : ℝ) / 4 ≤ 2 * b by linarith)
    (show (1 : ℝ) ≤ 2 * b₀ by linarith) ha2 ha₀2 hb2
  have hbe : b ≠ 0 := by linarith
  have hb₀e : b₀ ≠ 0 := by linarith
  have h₁ : 2 * a / (2 * b) = a / b := by field_simp
  have h₂ : 2 * a₀ / (2 * b₀) = a₀ / b₀ := by field_simp
  rw [h₁, h₂] at hh
  nlinarith only [hh]

/-- Stability of the next coupling multiplied by the target scale squared. -/
theorem coupling_quotient_error
    {P₀ E J J₀ S S₀ dE dJ dS berr : ℝ}
    (hP₀ : 0 < P₀) (hE : 1 ≤ E) (hEE : E - 1 ≤ dE) (hdE : dE ≤ 1)
    (hJE : |J - J₀| ≤ dJ) (hJEsmall : dJ ≤ P₀ / 4)
    (hJ₀ : 1 / 2 ≤ J₀ / P₀) (hJ₀upper : J₀ / P₀ ≤ 2)
    (hSE : |S - S₀| ≤ dS) (hS₀ : |S₀| ≤ 20)
    (hideal : |S₀ / (J₀ / P₀) - 1| ≤ berr) :
    |P₀ * S / (J * sqrt E) - 1| ≤ berr + 8 * dS + 640 * (dJ / P₀) + 640 * dE := by
  have hP₀ne : P₀ ≠ 0 := ne_of_gt hP₀
  obtain ⟨hrootE, hrootE2, hrootEE⟩ := sqrt_unit_error hE hEE hdE
  have hJscaled : |J / P₀ - J₀ / P₀| ≤ dJ / P₀ := by
    rw [← sub_div, abs_div, abs_of_pos hP₀]
    exact div_le_div_of_nonneg_right hJE hP₀.le
  have hJsmall : dJ / P₀ ≤ 1 / 4 := (div_le_iff₀ hP₀).mpr (by nlinarith only [hJEsmall])
  have hJlower : 1 / 4 ≤ J / P₀ := by
    have hh := (abs_le.mp hJscaled).1
    nlinarith only [hh, hJ₀, hJsmall]
  have hden : 1 / 4 ≤ (J / P₀) * sqrt E := by
    have hh := mul_le_mul hJlower hrootE (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : 0 ≤ J / P₀)
    nlinarith only [hh]
  have hJ₀abs : |J₀ / P₀| ≤ 2 := by rw [abs_of_nonneg (by linarith : 0 ≤ J₀ / P₀)]; exact hJ₀upper
  have hdenDiff : |(J / P₀) * sqrt E - J₀ / P₀| ≤ 2 * (dJ / P₀) + 2 * dE := by
    have hh := abs_product_difference hJscaled hrootEE hJ₀abs
      (show |sqrt E| ≤ 2 by rw [abs_of_nonneg (sqrt_nonneg E)]; exact hrootE2)
    simpa only [mul_one, mul_comm (dJ / P₀) 2] using hh
  have hdiff := quotient_error_half_denominator hden hJ₀ hSE hS₀ hdenDiff
  have hJpos : 0 < J := by
    have hh : 0 < J / P₀ := by linarith only [hJlower]
    exact (div_pos_iff_of_pos_right hP₀).mp hh
  have hid : P₀ * S / (J * sqrt E) = S / ((J / P₀) * sqrt E) := by field_simp
  rw [hid]
  have ht := abs_add_le (S / ((J / P₀) * sqrt E) - S₀ / (J₀ / P₀)) (S₀ / (J₀ / P₀) - 1)
  have hsum : S / ((J / P₀) * sqrt E) - S₀ / (J₀ / P₀) + (S₀ / (J₀ / P₀) - 1) =
      S / ((J / P₀) * sqrt E) - 1 := by ring
  rw [hsum] at ht
  nlinarith only [ht, hdiff, hideal]

/-- Absolute bounds for the ideal inversion-coordinate frame quantities. -/
theorem ideal_frame_absolute_bounds
    {ε y z : ℝ} (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 4)
    (hy : 0 ≤ y) (hysmall : y ≤ 1 / 2) (hz : 0 ≤ z) (hzupper : z ≤ 4) :
    idealFrameDenominator ε y z ≤ 2 ∧ |idealFrameNumerator ε y z| ≤ 20 := by
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith only [hy, hysmall]
  have hy3 : y ^ 3 ≤ 1 / 8 := by
    have hh := pow_le_pow_left₀ hy hysmall 3
    norm_num at hh
    exact hh
  have hy4 : y ^ 4 ≤ 1 / 16 := by
    have hh := pow_le_pow_left₀ hy hysmall 4
    norm_num at hh
    exact hh
  have hz2 : z ^ 2 ≤ 16 := by nlinarith only [hz, hzupper]
  have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith only [hε, hεsmall]
  have hT : ε ^ 2 * y ^ 2 ≤ 1 / 64 := by
    have hh := mul_le_mul hε2 hy2 (sq_nonneg y) (by norm_num : (0 : ℝ) ≤ 1 / 16)
    nlinarith only [hh]
  have hZ : (1 + y ^ 4) * z ^ 2 ≤ 17 := by
    have hh := mul_le_mul (show 1 + y ^ 4 ≤ 17 / 16 by linarith only [hy4]) hz2
      (sq_nonneg z) (by norm_num : (0 : ℝ) ≤ 17 / 16)
    nlinarith only [hh]
  have hεz : ε * z ≤ 1 := by
    have hh := mul_le_mul hεsmall hzupper hz (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith only [hh]
  have hU : 2 * ε * z * y ^ 3 ≤ 1 / 4 := by
    have hh := mul_le_mul hεz hy3 (pow_nonneg hy 3) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [hh]
  have hT0 : 0 ≤ ε ^ 2 * y ^ 2 := mul_nonneg (sq_nonneg ε) (sq_nonneg y)
  have hZ0 : 0 ≤ (1 + y ^ 4) * z ^ 2 := by positivity
  have hU0 : 0 ≤ 2 * ε * z * y ^ 3 := by positivity
  constructor
  · unfold idealFrameDenominator
    nlinarith only [hT0, hU]
  · unfold idealFrameNumerator
    apply abs_le.mpr
    constructor <;> nlinarith only [hT0, hZ0, hU0, hT, hZ, hU]

theorem target_sqrt_identity {y : ℝ} (hy : y ≠ 0) :
    sqrt (1 + (y⁻¹) ^ 4) = sqrt (1 + y ^ 4) / y ^ 2 := by
  have hid : 1 + (y⁻¹) ^ 4 = (1 + y ^ 4) / (y ^ 2) ^ 2 := by field_simp; ring
  rw [hid, Real.sqrt_div (by positivity : 0 ≤ 1 + y ^ 4), sqrt_sq (sq_nonneg y)]

/-- Ideal frame renewal expressed directly in the original scalar
solution and the target time, rather than in auxiliary Riccati variables. -/
theorem equation30_target_ideal_quantities
    {ε y : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hy : 0 < y) (hysmall : y ≤ 1 / 2)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    let t := y⁻¹ / ε
    let P₀ := ε ^ 2 * t ^ 2
    let Q₀ := -2 * ε ^ 2 * t
    let r₀ := -V₁ t / V t
    let J₀ := P₀ + ε ^ 2 + Q₀ * r₀
    let S₀ := idealCrossNumerator (ε ^ 2) P₀ Q₀ r₀
    1 ≤ P₀ ∧ 1 / 2 ≤ J₀ / P₀ ∧ J₀ / P₀ ≤ 2 ∧ |S₀| ≤ 20 ∧
      |J₀ / sqrt (1 + P₀ ^ 2) - 1| ≤ y ^ 4 + ε ^ 2 * y ^ 2 + 8 * ε * y ^ 3 ∧
      |S₀ / (J₀ / P₀) - 1| ≤ 1500 * ε := by
  let t := y⁻¹ / ε
  let P₀ := ε ^ 2 * t ^ 2
  let Q₀ := -2 * ε ^ 2 * t
  let r₀ := -V₁ t / V t
  let J₀ := P₀ + ε ^ 2 + Q₀ * r₀
  let S₀ := idealCrossNumerator (ε ^ 2) P₀ Q₀ r₀
  let z := -ε * invertedScalarDeriv ε V V₁ y / invertedScalar ε V y
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hyne : y ≠ 0 := ne_of_gt hy
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hVp := equation30_global_positive hε hεsmall hV hflux hV0 hV₁0 t ht0
  have hPr : P₀ = (y⁻¹) ^ 2 := by dsimp [P₀, t]; field_simp
  have hQr : Q₀ = -2 * ε * y⁻¹ := by dsimp [Q₀, t]; field_simp
  have hr : r₀ = ε * y - z * y ^ 2 := by
    have hh := inverted_logarithmic_identity (V₁ := V₁) hεne hyne (ne_of_gt hVp)
    dsimp [r₀, t, z]
    rw [neg_div]
    nlinarith only [hh]
  have hJr : J₀ = idealFrameDenominator ε y z / y ^ 2 := by
    dsimp [J₀]
    rw [hPr, hQr, hr]
    exact (ideal_frame_identities hyne).1
  have hSr : S₀ = idealFrameNumerator ε y z := by
    dsimp [S₀, idealCrossNumerator]
    rw [hPr, hQr, hr]
    convert! (ideal_frame_identities (ε := ε) (z := z) hyne).2 using 1
    ring
  have hR := equation30_inverted_riccati_range hε hεsmall hV hflux hV0 hV₁0 y hy (by linarith)
  have hB := equation30_ideal_frame_bounds hε hεsmall hV hflux hV0 hV₁0 y hy hysmall
  have hA := ideal_frame_absolute_bounds hε.le hεsmall hy.le hysmall hR.1 hR.2
  have hJP : J₀ / P₀ = idealFrameDenominator ε y z := by rw [hJr, hPr]; field_simp
  have hJroot : J₀ / sqrt (1 + P₀ ^ 2) = idealFrameDenominator ε y z / sqrt (1 + y ^ 4) := by
    rw [hJr, hPr]
    have hid : ((y⁻¹) ^ 2) ^ 2 = (y⁻¹) ^ 4 := by ring
    rw [hid, target_sqrt_identity hyne]
    field_simp
  have hyinv : 1 ≤ y⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hy).mpr (by linarith)
  change 1 ≤ P₀ ∧ 1 / 2 ≤ J₀ / P₀ ∧ J₀ / P₀ ≤ 2 ∧ |S₀| ≤ 20 ∧
    |J₀ / sqrt (1 + P₀ ^ 2) - 1| ≤ _ ∧ |S₀ / (J₀ / P₀) - 1| ≤ _
  rw [hJP, hSr, hJroot]
  refine ⟨?_, hB.1, hA.1, hA.2, hB.2.2.1, hB.2.2.2⟩
  rw [hPr]
  nlinarith only [hyinv]

/-- The perturbed target ray keeps the shear compression strictly negative
with the reciprocal target-time magnitude used in equation (35). -/
theorem perturbed_target_compression
    {β t ε H P Q N ρ : ℝ}
    (hβ : 0 < β) (ht : 0 < t) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (hscale : 1 ≤ β * t ^ 2) (_hρ : 0 ≤ ρ) (hρsmall : ρ ≤ 1 / 2) (hρQ : ρ ≤ β * t)
    (hP : |P - β * t ^ 2| ≤ ρ) (hQ : |Q + 2 * β * t| ≤ ρ) (hN : |N - 1| ≤ ρ)
    (hεQ : |ε * Q| ≤ 1 / 2) :
    H * ε * Q * P / rayDenominator ε P Q N ≤ -(H * ε) / (10 * t) := by
  have hPb := abs_le.mp hP
  have hQb := abs_le.mp hQ
  have hNb := abs_le.mp hN
  have hPlower : β * t ^ 2 / 2 ≤ P := by nlinarith only [hPb, hρsmall, hscale]
  have hPupper : P ≤ 3 / 2 * (β * t ^ 2) := by nlinarith only [hPb, hρsmall, hscale]
  have hPpos : 0 < P := by nlinarith only [hPlower, hscale]
  have hQupper : Q ≤ -β * t := by nlinarith only [hQb, hρQ]
  have hNabs : |N| ≤ 3 / 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hNb, hρsmall]
  have hPabs : |P| ≤ 3 / 2 * (β * t ^ 2) := by rwa [abs_of_pos hPpos]
  have hPsq : P ^ 2 ≤ 9 / 4 * (β * t ^ 2) ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg P) (by positivity : 0 ≤ 3 / 2 * (β * t ^ 2))).mpr hPabs
    rw [sq_abs] at hh
    nlinarith only [hh]
  have hNsq : N ^ 2 ≤ 9 / 4 := by
    have hh := (sq_le_sq₀ (abs_nonneg N) (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr hNabs
    rw [sq_abs] at hh
    nlinarith only [hh]
  have hεQsq : ε ^ 2 * Q ^ 2 ≤ 1 / 4 := by
    have hh := (sq_le_sq₀ (abs_nonneg (ε * Q)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hεQ
    rw [sq_abs] at hh
    nlinarith only [hh]
  have hscale2 : 1 ≤ (β * t ^ 2) ^ 2 := by nlinarith only [hscale]
  have hDupper : rayDenominator ε P Q N ≤ 5 * β ^ 2 * t ^ 4 := by
    unfold rayDenominator
    nlinarith only [hPsq, hNsq, hεQsq, hscale2]
  have hDpos : 0 < rayDenominator ε P Q N := by
    unfold rayDenominator
    have hh : 0 < P ^ 2 := sq_pos_of_pos hPpos
    positivity
  have hQP : Q * P ≤ -(β ^ 2 * t ^ 3) / 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hQupper hPpos.le
    have h₂ := mul_le_mul_of_nonneg_left hPlower (mul_nonneg hβ.le ht.le)
    nlinarith only [h₁, h₂]
  have hHε : 0 ≤ H * ε := mul_nonneg hH hε
  have hnum := mul_le_mul_of_nonneg_left hQP hHε
  have hnumtime := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ 10 * t)
  have hden := mul_le_mul_of_nonneg_left hDupper hHε
  apply (div_le_div_iff₀ hDpos (by positivity : 0 < 10 * t)).mpr
  nlinarith only [hnumtime, hden]

/-- The coordinate quadratic form of a real three-by-three matrix. -/
def quadraticForm3 (B : Fin 3 → Fin 3 → ℝ) (p q n : ℝ) : ℝ :=
  p * (B 0 0 * p + B 0 1 * q + B 0 2 * n) +
  q * (B 1 0 * p + B 1 1 * q + B 1 2 * n) +
  n * (B 2 0 * p + B 2 1 * q + B 2 2 * n)

theorem quadratic_form_bound
    {B : Fin 3 → Fin 3 → ℝ} {G p q n : ℝ}
    (hB : ∀ i j, |B i j| ≤ G) :
    |quadraticForm3 B p q n| ≤ 3 * G * (p ^ 2 + q ^ 2 + n ^ 2) := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hB 0 0)
  have hrow0 := three_term_bound (p := p) (q := q) (n := n) (hB 0 0) (hB 0 1) (hB 0 2)
  have hrow1 := three_term_bound (p := p) (q := q) (n := n) (hB 1 0) (hB 1 1) (hB 1 2)
  have hrow2 := three_term_bound (p := p) (q := q) (n := n) (hB 2 0) (hB 2 1) (hB 2 2)
  have h₀ := mul_le_mul_of_nonneg_left hrow0 (abs_nonneg p)
  have h₁ := mul_le_mul_of_nonneg_left hrow1 (abs_nonneg q)
  have h₂ := mul_le_mul_of_nonneg_left hrow2 (abs_nonneg n)
  have ht0 := abs_add_le (p * (B 0 0 * p + B 0 1 * q + B 0 2 * n))
    (q * (B 1 0 * p + B 1 1 * q + B 1 2 * n))
  have ht1 := abs_add_le
    (p * (B 0 0 * p + B 0 1 * q + B 0 2 * n) + q * (B 1 0 * p + B 1 1 * q + B 1 2 * n))
    (n * (B 2 0 * p + B 2 1 * q + B 2 2 * n))
  simp only [abs_mul] at ht0 ht1
  have hnorm : norm3 p q n ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + n ^ 2) := by
    have h₁ := sq_nonneg (|p| - |q|)
    have h₂ := sq_nonneg (|p| - |n|)
    have h₃ := sq_nonneg (|q| - |n|)
    have hp := sq_abs p
    have hq := sq_abs q
    have hn := sq_abs n
    unfold norm3
    nlinarith only [h₁, h₂, h₃, hp, hq, hn]
  have hm := mul_le_mul_of_nonneg_left hnorm hG
  unfold quadraticForm3 norm3 at *
  nlinarith only [h₀, h₁, h₂, ht0, ht1, hm]

/-- The full normalized compression is the negative shear term plus a
controlled contribution from the older gradient and the packet error. -/
theorem parent_ray_compression
    {B E : Fin 3 → Fin 3 → ℝ} {H ε P Q N G : ℝ}
    (hD : 0 < rayDenominator ε P Q N)
    (hB : ∀ i j, |B i j + E i j| ≤ G) :
    quadraticForm3 (parentEntry B E H) P (ε * Q) N / rayDenominator ε P Q N ≤
      H * ε * Q * P / rayDenominator ε P Q N + 3 * G := by
  have hid : quadraticForm3 (parentEntry B E H) P (ε * Q) N =
      H * ε * Q * P + quadraticForm3 (fun i j => B i j + E i j) P (ε * Q) N := by
    norm_num [quadraticForm3, parentEntry, Fin.ext_iff]
    ring
  have hb := quadratic_form_bound (p := P) (q := ε * Q) (n := N) hB
  have hquad : quadraticForm3 (fun i j => B i j + E i j) P (ε * Q) N ≤
      3 * G * rayDenominator ε P Q N := by
    have hh := le_abs_self (quadraticForm3 (fun i j => B i j + E i j) P (ε * Q) N)
    unfold rayDenominator
    nlinarith only [hh, hb]
  rw [hid, add_div]
  gcongr
  exact (div_le_iff₀ hD).mpr hquad

/-- The ideal pressure-to-velocity ratio at the inverse target scale. -/
noncomputable def idealTargetPressure (ε y : ℝ) (V V₁ : ℝ → ℝ) : ℝ :=
  let t := y⁻¹ / ε
  ε ^ 2 * t ^ 2 + ε ^ 2 + (-2 * ε ^ 2 * t) * (-V₁ t / V t)

/-- The ideal cross numerator at the inverse target scale. -/
noncomputable def idealTargetCross (ε y : ℝ) (V V₁ : ℝ → ℝ) : ℝ :=
  let t := y⁻¹ / ε
  idealCrossNumerator (ε ^ 2) (ε ^ 2 * t ^ 2) (-2 * ε ^ 2 * t) (-V₁ t / V t)

/-- Actual target-frame renewal, with all ideal quantities obtained from
the scalar equation and all perturbation losses displayed explicitly. -/
theorem equation30_target_frame_renewal
    {ε y D E J S dD dE dJ dS : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hy : 0 < y) (hysmall : y ≤ 1 / 2)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0)
    (hD : 1 / 4 ≤ D) (hE : 1 ≤ E)
    (hDE : |D - (1 + (y⁻¹) ^ 4)| ≤ dD) (hEE : E - 1 ≤ dE) (hdE : dE ≤ 1)
    (hJE : |J - idealTargetPressure ε y V V₁| ≤ dJ) (hJEsmall : dJ ≤ (y⁻¹) ^ 2 / 4)
    (hSE : |S - idealTargetCross ε y V V₁| ≤ dS) :
    |J / (sqrt D * sqrt E) - 1| ≤
      y ^ 4 + ε ^ 2 * y ^ 2 + 8 * ε * y ^ 3 + 4 * dJ +
        16 * (y⁻¹) ^ 2 * dD + 16 * (y⁻¹) ^ 4 * dE ∧
    |(y⁻¹) ^ 2 * S / (J * sqrt E) - 1| ≤
      1500 * ε + 8 * dS + 640 * (dJ / (y⁻¹) ^ 2) + 640 * dE := by
  let t := y⁻¹ / ε
  let P₀ := (y⁻¹) ^ 2
  let J₀ := idealTargetPressure ε y V V₁
  let S₀ := idealTargetCross ε y V V₁
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hPeq : ε ^ 2 * t ^ 2 = P₀ := by dsimp [t, P₀]; field_simp
  have hI := equation30_target_ideal_quantities hε hεsmall hy hysmall hV hflux hV0 hV₁0
  change 1 ≤ ε ^ 2 * t ^ 2 ∧ 1 / 2 ≤ J₀ / (ε ^ 2 * t ^ 2) ∧
    J₀ / (ε ^ 2 * t ^ 2) ≤ 2 ∧ |S₀| ≤ 20 ∧
    |J₀ / sqrt (1 + (ε ^ 2 * t ^ 2) ^ 2) - 1| ≤ _ ∧
    |S₀ / (J₀ / (ε ^ 2 * t ^ 2)) - 1| ≤ _ at hI
  rw [hPeq] at hI
  obtain ⟨hP₀, hJ₀lower, hJ₀upper, hS₀, hAideal, hBideal⟩ := hI
  have hP₀pos : 0 < P₀ := by linarith
  have hJ₀pos : 0 < J₀ := by
    have hh := (le_div_iff₀ hP₀pos).mp hJ₀lower
    nlinarith only [hh, hP₀pos]
  have hJ₀abs : |J₀| ≤ 2 * P₀ := by
    rw [abs_of_pos hJ₀pos]
    exact (div_le_iff₀ hP₀pos).mp hJ₀upper
  have hD₀ : 1 ≤ 1 + P₀ ^ 2 := by nlinarith [sq_nonneg P₀]
  have hroot : sqrt (1 + P₀ ^ 2) ≤ 2 * P₀ := by
    have hh := sq_sqrt (by positivity : 0 ≤ 1 + P₀ ^ 2)
    have hn := sqrt_nonneg (1 + P₀ ^ 2)
    nlinarith only [hh, hn, hP₀]
  have hD₀eq : 1 + P₀ ^ 2 = 1 + (y⁻¹) ^ 4 := by dsimp [P₀]; ring
  have hDE' : |D - (1 + P₀ ^ 2)| ≤ dD := by rwa [hD₀eq]
  have ha := expansion_quotient_error hD hD₀ hE hDE' hEE hdE hJE hJ₀abs hroot hAideal
  have hb := coupling_quotient_error hP₀pos hE hEE hdE hJE hJEsmall hJ₀lower hJ₀upper hSE hS₀ hBideal
  constructor
  · dsimp [P₀] at ha
    nlinarith only [ha]
  · exact hb

end EulerPacketFrameRenewal

end

section

open Set

namespace EulerPacketFrameQuantitative

open Real EulerPacketGrowth EulerPacketRay EulerPacketBridge EulerPacketFrameStability EulerPacketFrameRenewal

/-- Comparison of the polynomial losses on a common time scale. -/
theorem scaled_power_le
    {Θ K e : ℝ} {n m : ℕ} (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hnm : n ≤ m) :
    e * Θ ^ n ≤ K * e * Θ ^ m := by
  have hpow := pow_le_pow_right₀ hΘ hnm
  have hm := mul_le_mul_of_nonneg_left hpow he
  have hKmul := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ e * Θ ^ m)
  nlinarith only [hm, hKmul]

/-- Explicit polynomial control of all target-frame perturbation losses. -/
theorem frame_error_polynomial_bounds
    {Θ K e ε P₀ : ℝ}
    (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hsmall : 1000000 * K * e * Θ ^ 40 ≤ 1)
    (hP₀ : 1 ≤ P₀) (hP₀upper : P₀ ≤ Θ ^ 2) :
    let ρ := 800 * e * Θ ^ 5
    let η := K * e * Θ ^ 29
    let dD := 6 * ρ * Θ ^ 2 + 9 * ε ^ 2 * Θ ^ 4
    let dE := 3681 * ε ^ 2 * Θ ^ 4
    let dJ := 1470 * e * Θ ^ 4 + 20 * ρ + 20 * Θ ^ 2 * η
    let dS := (1100 * ρ + 400 * η + 2520 * e * Θ ^ 2 + 500 * ε ^ 2) * Θ ^ 4
    ρ ≤ 1 / 2 ∧ η ≤ 1 / 2 ∧ 210 * e * Θ ^ 2 ≤ 1 ∧ dE ≤ 1 ∧ dJ ≤ P₀ / 4 ∧
      4 * dJ + 16 * P₀ * dD + 16 * P₀ ^ 2 * dE ≤ 30000000 * K * e * Θ ^ 40 ∧
      8 * dS + 640 * (dJ / P₀) + 640 * dE ≤ 30000000 * K * e * Θ ^ 40 := by
  let ρ := 800 * e * Θ ^ 5
  let η := K * e * Θ ^ 29
  let dD := 6 * ρ * Θ ^ 2 + 9 * ε ^ 2 * Θ ^ 4
  let dE := 3681 * ε ^ 2 * Θ ^ 4
  let dJ := 1470 * e * Θ ^ 4 + 20 * ρ + 20 * Θ ^ 2 * η
  let dS := (1100 * ρ + 400 * η + 2520 * e * Θ ^ 2 + 500 * ε ^ 2) * Θ ^ 4
  let M := K * e * Θ ^ 40
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMb : 1000000 * M ≤ 1 := by dsimp [M]; nlinarith only [hsmall]
  have hp (n : ℕ) (hn : n ≤ 40) : e * Θ ^ n ≤ M := scaled_power_le hΘ hK he hn
  have hKp (n : ℕ) (hn : n ≤ 40) : K * e * Θ ^ n ≤ M := by
    have hh := pow_le_pow_right₀ hΘ hn
    have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ K * e)
    exact hm
  have he1 : e ≤ 1 := by
    have hh := hp 0 (by decide)
    norm_num at hh
    nlinarith only [hh, hMb]
  have hε1 : ε ≤ 1 := hεe.trans he1
  have hε2 : ε ^ 2 ≤ e := by nlinarith only [hε, hε1, hεe]
  have hεp (n : ℕ) (hn : n ≤ 40) : ε ^ 2 * Θ ^ n ≤ M := by
    have hh := mul_le_mul_of_nonneg_right hε2 (by positivity : 0 ≤ Θ ^ n)
    exact hh.trans (hp n hn)
  have hρb : ρ ≤ 1 / 2 := by have hh := hp 5 (by decide); dsimp [ρ]; nlinarith only [hh, hMb]
  have hηb : η ≤ 1 / 2 := by have hh := hKp 29 (by decide); dsimp [η]; nlinarith only [hh, hMb]
  have hAb : 210 * e * Θ ^ 2 ≤ 1 := by have hh := hp 2 (by decide); nlinarith only [hh, hMb]
  have hEb : dE ≤ 1 := by have hh := hεp 4 (by decide); dsimp [dE]; nlinarith only [hh, hMb]
  have hJbound : dJ ≤ 17490 * M := by
    have h4 := hp 4 (by decide)
    have h5 := hp 5 (by decide)
    have h31 := hKp 31 (by decide)
    dsimp [dJ, ρ, η]
    nlinarith only [h4, h5, h31]
  have hJb : dJ ≤ P₀ / 4 := by nlinarith only [hJbound, hMb, hP₀]
  have hD0 : 0 ≤ dD := by dsimp [dD, ρ]; positivity
  have hE0 : 0 ≤ dE := by dsimp [dE]; positivity
  have hJ0 : 0 ≤ dJ := by dsimp [dJ, ρ, η]; positivity
  have hP₀0 : 0 ≤ P₀ := by linarith
  have hP₀sq : P₀ ^ 2 ≤ Θ ^ 4 := by
    have hh := (sq_le_sq₀ hP₀0 (sq_nonneg Θ)).mpr hP₀upper
    nlinarith only [hh]
  have hPD : P₀ * dD ≤ 4809 * M := by
    have hm := mul_le_mul_of_nonneg_right hP₀upper hD0
    have h9 := hp 9 (by decide)
    have h6 := hεp 6 (by decide)
    dsimp [dD, ρ] at hm ⊢
    nlinarith only [hm, h9, h6]
  have hPE : P₀ ^ 2 * dE ≤ 3681 * M := by
    have hm := mul_le_mul_of_nonneg_right hP₀sq hE0
    have h8 := hεp 8 (by decide)
    dsimp [dE] at hm ⊢
    nlinarith only [hm, h8]
  have hSbound : dS ≤ 883420 * M := by
    have h9 := hp 9 (by decide)
    have h33 := hKp 33 (by decide)
    have h6 := hp 6 (by decide)
    have h4 := hεp 4 (by decide)
    dsimp [dS, ρ, η]
    nlinarith only [h9, h33, h6, h4]
  have hEbound : dE ≤ 3681 * M := by
    have hh := hεp 4 (by decide)
    dsimp [dE]
    nlinarith only [hh]
  have hJdiv : dJ / P₀ ≤ dJ := by
    apply (div_le_iff₀ (by linarith : 0 < P₀)).mpr
    nlinarith only [mul_nonneg hJ0 (sub_nonneg.mpr hP₀)]
  change ρ ≤ 1 / 2 ∧ η ≤ 1 / 2 ∧ 210 * e * Θ ^ 2 ≤ 1 ∧ dE ≤ 1 ∧ dJ ≤ P₀ / 4 ∧
    4 * dJ + 16 * P₀ * dD + 16 * P₀ ^ 2 * dE ≤ 30000000 * K * e * Θ ^ 40 ∧
    8 * dS + 640 * (dJ / P₀) + 640 * dE ≤ 30000000 * K * e * Θ ^ 40
  dsimp [M] at hJbound hPD hPE hSbound hEbound hM
  refine ⟨hρb, hηb, hAb, hEb, hJb, ?_, ?_⟩
  · nlinarith only [hJbound, hPD, hPE, hM]
  · nlinarith only [hSbound, hJbound, hJdiv, hEbound, hM]

/-- The source's `Θ^40` frame-renewal estimate, derived from coefficient,
ray, and relative state errors and the actual scalar initial value problem. -/
theorem frame_renewal_order40
    {σ y Θ K e ε P Q N r : ℝ} {A : Fin 3 → Fin 3 → ℝ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hy : 0 < y) (hysmall : y ≤ 1 / 2)
    (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (htΘ : y⁻¹ / σ ≤ Θ) (hsmall : 1000000 * K * e * Θ ^ 40 ≤ 1)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hP : |P - (y⁻¹) ^ 2| ≤ 800 * e * Θ ^ 5)
    (hQ : |Q + 2 * σ * y⁻¹| ≤ 800 * e * Θ ^ 5)
    (hN : |N - 1| ≤ 800 * e * Θ ^ 5)
    (hr : |r + Z₁ (y⁻¹ / σ) / Z (y⁻¹ / σ)| ≤ 10 * (K * e * Θ ^ 29))
    (hA : ∀ i j, |A i j - idealVelocityEntry (σ ^ 2) i j| ≤ 3 * e) :
    let w := velocityThird P Q N r 1
    let D := rayDenominator ε P Q N
    let E := velocityDirectionNormSq ε r w
    let J := velocityNumerator A P Q N r 1 w
    let S := frameCrossNumerator ε P Q N r w (rowAction A 0 r w) (rowAction A 1 r w) (rowAction A 2 r w)
    |J / (sqrt D * sqrt E) - 1| ≤
      y ^ 4 + σ ^ 2 * y ^ 2 + 8 * σ * y ^ 3 + 30000000 * K * e * Θ ^ 40 ∧
    |(y⁻¹) ^ 2 * S / (J * sqrt E) - 1| ≤ 1500 * σ + 30000000 * K * e * Θ ^ 40 := by
  let t := y⁻¹ / σ
  let P₀ := (y⁻¹) ^ 2
  let Q₀ := -2 * σ * y⁻¹
  let r₀ := -Z₁ t / Z t
  let ρ := 800 * e * Θ ^ 5
  let η := K * e * Θ ^ 29
  let dD := 6 * ρ * Θ ^ 2 + 9 * ε ^ 2 * Θ ^ 4
  let dE := 3681 * ε ^ 2 * Θ ^ 4
  let dJ := 1470 * e * Θ ^ 4 + 20 * ρ + 20 * Θ ^ 2 * η
  let dS := (1100 * ρ + 400 * η + 2520 * e * Θ ^ 2 + 500 * ε ^ 2) * Θ ^ 4
  let w := velocityThird P Q N r 1
  let D := rayDenominator ε P Q N
  let E := velocityDirectionNormSq ε r w
  let J := velocityNumerator A P Q N r 1 w
  let S := frameCrossNumerator ε P Q N r w (rowAction A 0 r w) (rowAction A 1 r w) (rowAction A 2 r w)
  have hΘ0 : 0 ≤ Θ := by linarith
  have hσne : σ ≠ 0 := ne_of_gt hσ
  have hyinv0 : 0 ≤ y⁻¹ := inv_nonneg.mpr hy.le
  have hyinv : 1 ≤ y⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hy).mpr (by linarith)
  have hyinvΘ : y⁻¹ ≤ Θ := by
    have hh := (div_le_iff₀ hσ).mp htΘ
    have hm := mul_le_mul_of_nonneg_left (show σ ≤ 1 by linarith) hΘ0
    nlinarith only [hh, hm]
  have ht : 1 ≤ t := by
    dsimp [t]
    apply (le_div_iff₀ hσ).mpr
    nlinarith only [hyinv, hσsmall]
  have hP₀ : 1 ≤ P₀ := by dsimp [P₀]; nlinarith only [hyinv]
  have hP₀upper : P₀ ≤ Θ ^ 2 := (sq_le_sq₀ hyinv0 hΘ0).mpr hyinvΘ
  have hP₀abs : |P₀| ≤ Θ ^ 2 := by rw [abs_of_nonneg (by dsimp [P₀]; positivity)]; exact hP₀upper
  have hQ₀abs : |Q₀| ≤ 2 * Θ ^ 2 := by
    dsimp [Q₀]
    rw [abs_mul, abs_mul, abs_of_pos hσ, abs_of_nonneg hyinv0]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hm := mul_le_mul_of_nonneg_right (show σ ≤ 1 by linarith) hyinv0
    have hΘ2 : Θ ≤ Θ ^ 2 := by nlinarith only [hΘ]
    nlinarith only [hm, hyinvΘ, hΘ2]
  have hσabs : |σ ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg σ)]; nlinarith only [hσ, hσsmall]
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hpoly := frame_error_polynomial_bounds hΘ hK he hε hεe hsmall hP₀ hP₀upper
  change ρ ≤ 1 / 2 ∧ η ≤ 1 / 2 ∧ 210 * e * Θ ^ 2 ≤ 1 ∧ dE ≤ 1 ∧ dJ ≤ P₀ / 4 ∧
    4 * dJ + 16 * P₀ * dD + 16 * P₀ ^ 2 * dE ≤ 30000000 * K * e * Θ ^ 40 ∧
    8 * dS + 640 * (dJ / P₀) + 640 * dE ≤ 30000000 * K * e * Θ ^ 40 at hpoly
  obtain ⟨hρsmall, hηsmall, hAsmall, hEsmall, hJsmall, hAbound, hBbound⟩ := hpoly
  have hQ' : |Q - Q₀| ≤ ρ := by
    have hid : Q - Q₀ = Q + 2 * σ * y⁻¹ := by dsimp [Q₀]; ring
    rwa [hid]
  have hr₀ : |r₀| ≤ 4 := by
    have hh := equation30_primary_logderivative_bound hσ hσsmall hZ hfluxZ hZ0 hZ₁0 t ht
    simpa only [r₀, neg_div, abs_neg] using hh
  have hr' : |r - r₀| ≤ 10 * η := by
    simpa only [r₀, t, neg_div, sub_neg_eq_add] using hr
  obtain ⟨hrabs, _, hwabs, _⟩ := third_ratio_error hΘ hρ hρsmall hη hηsmall hP₀abs hQ₀abs hP hQ' hN hr₀ hr'
  obtain ⟨_, hp, hq, hn, hw, hDlower, hDerror⟩ :=
    ray_geometric_bounds (ε := ε) (U := r) (V := 1) hΘ hρ hρsmall hP₀abs hQ₀abs hP hQ' hN
  have hDE : |D - (1 + (y⁻¹) ^ 4)| ≤ dD := by
    have hid : 1 + P₀ ^ 2 = 1 + (y⁻¹) ^ 4 := by dsimp [P₀]; ring
    rw [hid] at hDerror
    exact hDerror
  have hEnorm := velocity_direction_norm_bound (ε := ε) hΘ hrabs hwabs
  have hEE : E - 1 ≤ dE := hEnorm.2
  have hE : 1 ≤ E := hEnorm.1
  have hcross := frame_cross_error_from_matrix (ε := ε) hΘ hρ hρsmall hη hηsmall
    (by positivity : 0 ≤ 3 * e) (by nlinarith only [hAsmall] : 70 * (3 * e) * Θ ^ 2 ≤ 1)
    hσabs hP₀abs hQ₀abs hP hQ' hN hr₀ hr' hA
  have hSE' : |S - idealCrossNumerator (σ ^ 2) P₀ Q₀ r₀| ≤ dS := by
    dsimp only at hcross
    dsimp [S, dS]
    nlinarith only [hcross]
  let j := 147 * e * Θ ^ 4 + 2 * ρ
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hJraw : |J - ((P₀ + σ ^ 2) * 1 + Q₀ * r)| ≤ j * (|r| + |(1 : ℝ)|) := by
    have hh := velocity_numerator_error hΘ hρ (by positivity : 0 ≤ 3 * e) hσabs hA hp hq hn hP hQ' hN hw
    dsimp [J, j, w, P₀]
    nlinarith only [hh]
  have hpressure := pressure_ratio_error hΘ hη hηsmall hj (by norm_num : (0 : ℝ) < 1)
    hQ₀abs hr₀ (by simpa only [div_one] using hr') hJraw
  have hJE' : |J - (P₀ + σ ^ 2 + Q₀ * r₀)| ≤ dJ := by
    simp only [div_one] at hpressure
    dsimp [j, dJ] at *
    nlinarith only [hpressure]
  have hPeq : σ ^ 2 * t ^ 2 = P₀ := by dsimp [t, P₀]; field_simp
  have hQeq : -2 * σ ^ 2 * t = Q₀ := by dsimp [t, Q₀]; field_simp
  have hJideal : idealTargetPressure σ y Z Z₁ = P₀ + σ ^ 2 + Q₀ * r₀ := by
    change σ ^ 2 * t ^ 2 + σ ^ 2 + (-2 * σ ^ 2 * t) * r₀ = _
    rw [hPeq, hQeq]
  have hSideal : idealTargetCross σ y Z Z₁ = idealCrossNumerator (σ ^ 2) P₀ Q₀ r₀ := by
    change idealCrossNumerator (σ ^ 2) (σ ^ 2 * t ^ 2) (-2 * σ ^ 2 * t) r₀ = _
    rw [hPeq, hQeq]
  have hJE : |J - idealTargetPressure σ y Z Z₁| ≤ dJ := by rwa [hJideal]
  have hSE : |S - idealTargetCross σ y Z Z₁| ≤ dS := by rwa [hSideal]
  have hrenew := equation30_target_frame_renewal hσ hσsmall hy hysmall hZ hfluxZ hZ0 hZ₁0
    hDlower hE hDE hEE hEsmall hJE hJsmall hSE
  change |J / (sqrt D * sqrt E) - 1| ≤ _ ∧ |(y⁻¹) ^ 2 * S / (J * sqrt E) - 1| ≤ _
  constructor
  · have hh := hrenew.1
    dsimp [P₀] at hAbound
    nlinarith only [hh, hAbound]
  · have hh := hrenew.2
    exact hh.trans (by dsimp [P₀] at hBbound; nlinarith only [hBbound])

end EulerPacketFrameQuantitative

end

section

open Function intervalIntegral MeasureTheory Metric Set
open scoped Nat NNReal Topology

namespace EulerPacketExistence

section GlobalPicard

variable {E : Type*} [NormedAddCommGroup E]
  {a b : ℝ} (t₀ : Icc a b)

/-- Extend a continuous curve from a compact interval by endpoint values. -/
noncomputable def extendCurve (α : C(Icc a b, E)) (t : ℝ) : E :=
  α (projIcc a b (t₀.2.1.trans t₀.2.2) t)

theorem continuous_extendCurve (α : C(Icc a b, E)) : Continuous (extendCurve t₀ α) :=
  α.continuous.comp continuous_projIcc

theorem extendCurve_of_mem (α : C(Icc a b, E)) {t : ℝ} (ht : t ∈ Icc a b) :
    extendCurve t₀ α t = α ⟨t, ht⟩ := by
  simp only [extendCurve, projIcc_of_mem _ ht]

variable {f : ℝ → E → E} (hf : Continuous (uncurry f))

include hf

theorem continuous_comp_extendCurve (α : C(Icc a b, E)) :
    Continuous (fun t => f t (extendCurve t₀ α t)) :=
  hf.comp (continuous_id.prodMk (continuous_extendCurve t₀ α))

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- The Volterra map on all continuous curves, without a spatial-radius
restriction.  Global Lipschitz continuity makes an iterate contractive. -/
noncomputable def picardStep (x : E) (α : C(Icc a b, E)) : C(Icc a b, E) :=
  ⟨fun t => x + ∫ s in t₀.1..t.1, f s (extendCurve t₀ α s),
    (continuous_const.add (intervalIntegral.differentiable_integral_of_continuous
      (continuous_comp_extendCurve t₀ hf α)).continuous).comp continuous_subtype_val⟩

theorem picardStep_apply (x : E) (α : C(Icc a b, E)) (t : Icc a b) :
    picardStep t₀ hf x α t = x + ∫ s in t₀.1..t.1, f s (extendCurve t₀ α s) := rfl

variable {K : ℝ≥0} (hLip : ∀ t, LipschitzWith K (f t))

include hLip

theorem picard_iterate_point_bound (x : E) (α β : C(Icc a b, E)) (n : ℕ) (t : Icc a b) :
    dist (((picardStep t₀ hf x)^[n]) α t) (((picardStep t₀ hf x)^[n]) β t) ≤
      (K * |t.1 - t₀.1|) ^ n / n ! * dist α β := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := α) (g := β) t
  | succ n hn =>
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm, picardStep_apply,
      picardStep_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub
        ((continuous_comp_extendCurve t₀ hf _).intervalIntegrable _ _)
        ((continuous_comp_extendCurve t₀ hf _).intervalIntegrable _ _)]
    calc
      _ ≤ ∫ s in uIoc t₀.1 t.1, K ^ (n + 1) * |s - t₀.1| ^ n / n ! * dist α β := by
        rw [intervalIntegral.norm_intervalIntegral_eq]
        apply MeasureTheory.norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
        apply ae_restrict_mem measurableSet_Ioc |>.mono
        intro s hs
        have hsi : s ∈ Icc a b := (uIcc_subset_Icc t₀.2 t.2) (uIoc_subset_uIcc hs)
        rw [← dist_eq_norm, extendCurve_of_mem t₀ _ hsi, extendCurve_of_mem t₀ _ hsi]
        calc
          _ ≤ K * dist (((picardStep t₀ hf x)^[n]) α ⟨s, hsi⟩)
              (((picardStep t₀ hf x)^[n]) β ⟨s, hsi⟩) := (hLip s).dist_le_mul _ _
          _ ≤ K ^ (n + 1) * |s - t₀.1| ^ n / n ! * dist α β := by
            rw [pow_succ', mul_assoc, mul_div_assoc, mul_assoc]
            gcongr
            simpa only [mul_pow] using hn ⟨s, hsi⟩
      _ ≤ (K * |t.1 - t₀.1|) ^ (n + 1) / (n + 1) ! * dist α β := by
        apply le_of_abs_le
        rw [← intervalIntegral.abs_intervalIntegral_eq, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_div, intervalIntegral.integral_const_mul, abs_mul, abs_div,
          abs_mul, intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, abs_div,
          abs_pow, abs_pow, abs_dist, NNReal.abs_eq, abs_abs, mul_div, div_div, ← abs_mul,
          ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.factorial_succ, Nat.abs_cast, ← mul_pow]

theorem picard_iterate_bound (x : E) (α β : C(Icc a b, E)) (n : ℕ) :
    dist (((picardStep t₀ hf x)^[n]) α) (((picardStep t₀ hf x)^[n]) β) ≤
      (K * max (b - t₀.1) (t₀.1 - a)) ^ n / n ! * dist α β := by
  rw [ContinuousMap.dist_le]
  · intro t
    apply le_trans (picard_iterate_point_bound t₀ hf hLip x α β n t)
    gcongr
    exact abs_sub_le_max_sub t.2.1 t.2.2 _
  · have hmax : 0 ≤ max (b - t₀.1) (t₀.1 - a) := le_max_of_le_left (sub_nonneg.mpr t₀.2.2)
    positivity

theorem exists_picard_fixed_point (x : E) :
    ∃ α : C(Icc a b, E), IsFixedPt (picardStep t₀ hf x) α := by
  obtain ⟨n, hn⟩ := FloorSemiring.tendsto_pow_div_factorial_atTop (K * max (b - t₀.1) (t₀.1 - a))
    |>.eventually (gt_mem_nhds zero_lt_one) |>.exists
  have hnonneg : (0 : ℝ) ≤ (K * max (b - t₀.1) (t₀.1 - a)) ^ n / n ! := by
    have hmax : 0 ≤ max (b - t₀.1) (t₀.1 - a) := le_max_of_le_left (sub_nonneg.mpr t₀.2.2)
    positivity
  let C : ℝ≥0 := ⟨(K * max (b - t₀.1) (t₀.1 - a)) ^ n / n !, hnonneg⟩
  have hcontract : ContractingWith C ((picardStep t₀ hf x)^[n]) :=
    ⟨hn, LipschitzWith.of_dist_le_mul fun α β => picard_iterate_bound t₀ hf hLip x α β n⟩
  exact ⟨_, hcontract.isFixedPt_fixedPoint_iterate⟩

/-- A globally Lipschitz time-dependent vector field has a solution on
every finite interval.  Full derivatives also hold at the endpoints. -/
theorem exists_solution_on_compact_interval (x : E) :
    ∃ α : ℝ → E, α t₀.1 = x ∧
      ∀ t ∈ Icc a b, HasDerivAt α (f t (α t)) t := by
  obtain ⟨α, hfixed⟩ := exists_picard_fixed_point t₀ hf hLip x
  let u : ℝ → E := fun t => x + ∫ s in t₀.1..t, f s (extendCurve t₀ α s)
  have heq : ∀ t ∈ Icc a b, u t = extendCurve t₀ α t := by
    intro t ht
    have hh := congrArg (fun v : C(Icc a b, E) => v ⟨t, ht⟩) hfixed
    rw [extendCurve_of_mem t₀ α ht]
    exact hh
  have hc := continuous_comp_extendCurve t₀ hf α
  refine ⟨u, by simp [u], ?_⟩
  intro t ht
  have hd := (intervalIntegral.integral_hasDerivAt_right (a := t₀.1) (b := t) (hc.intervalIntegrable t₀.1 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add x
  change HasDerivAt u (f t (u t)) t
  rw [heq t ht]
  exact hd

end GlobalPicard

/-- Global existence for a jointly continuous vector field with a uniform
global Lipschitz constant in the state variable.  Finite-interval solutions
are glued using the proved ODE uniqueness theorem. -/
theorem exists_global_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {K : ℝ≥0}
    (hf : Continuous (uncurry f)) (hLip : ∀ t, LipschitzWith K (f t)) (x : E) :
    ∃ u : ℝ → E, u 0 = x ∧ ∀ t, HasDerivAt u (f t (u t)) t := by
  classical
  have hlocal : ∀ R : ℝ, 0 < R → ∃ u : ℝ → E, u 0 = x ∧
      ∀ t ∈ Icc (-R) R, HasDerivAt u (f t (u t)) t := by
    intro R hR
    let t₀ : Icc (-R) R := ⟨0, by constructor <;> linarith⟩
    exact exists_solution_on_compact_interval t₀ hf hLip x
  choose v hv0 hvd using hlocal
  let u : ℝ → E := fun t => v (|t| + 1) (by positivity) t
  have hagree : ∀ R (hR : 0 < R), EqOn u (v R hR) (Ioo (-R) R) := by
    intro R hR s hs
    let R' := |s| + 1
    have hR' : 0 < R' := by dsimp [R']; positivity
    let B := min R R'
    have hB : 0 < B := lt_min hR hR'
    have hBR : B ≤ R := min_le_left _ _
    have hBR' : B ≤ R' := min_le_right _ _
    have hzero : (0 : ℝ) ∈ Ioo (-B) B := by constructor <;> linarith
    have hsB : s ∈ Ioo (-B) B := by
      apply abs_lt.mp
      apply lt_min (abs_lt.mpr hs)
      dsimp [R']
      linarith
    have heq := ODE_solution_unique_of_mem_Ioo (v := f) (s := fun _ => (univ : Set E))
      (fun t _ => (hLip t).lipschitzOnWith) hzero
      (fun t ht => ⟨hvd R hR t (by constructor <;> linarith [ht.1, ht.2]), mem_univ _⟩)
      (fun t ht => ⟨hvd R' hR' t (by constructor <;> linarith [ht.1, ht.2]), mem_univ _⟩)
      (by rw [hv0 R hR, hv0 R' hR'])
    exact (heq hsB).symm
  refine ⟨u, ?_, ?_⟩
  · exact hv0 (|0| + 1) (by positivity)
  · intro t
    let R := |t| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have ht : t ∈ Ioo (-R) R := by
      apply abs_lt.mp
      dsimp [R]
      linarith
    have heq : u =ᶠ[𝓝 t] v R hR := Filter.eventually_of_mem
      (Ioo_mem_nhds ht.1 ht.2) (fun s hs => hagree R hR hs)
    have hd := hvd R hR t (Ioo_subset_Icc_self ht)
    rw [hagree R hR ht]
    exact hd.congr_of_eventuallyEq heq

/-- The displacement coefficient in the first-order form of equation (30). -/
noncomputable def scalarCoefficientA (β t : ℝ) : ℝ :=
  2 * (1 - β * (β * t ^ 2)) / (1 + (β * t ^ 2) ^ 2)

/-- The velocity coefficient in the first-order form of equation (30). -/
noncomputable def scalarCoefficientB (β t : ℝ) : ℝ :=
  -(4 * β ^ 2 * t ^ 3) / (1 + (β * t ^ 2) ^ 2)

/-- The scalar equation as a globally Lipschitz two-dimensional system. -/
noncomputable def scalarVectorField (β t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, scalarCoefficientA β t * x.1 + scalarCoefficientB β t * x.2)

theorem scalar_coefficient_bounds
    {β t : ℝ} (hβ : 0 ≤ β) (hβupper : β ≤ 1) :
    |scalarCoefficientA β t| ≤ 3 ∧ |scalarCoefficientB β t| ≤ 4 := by
  have hD : 0 < 1 + (β * t ^ 2) ^ 2 := by positivity
  have hx : 0 ≤ β * t ^ 2 := mul_nonneg hβ (sq_nonneg t)
  have hβx : β * (β * t ^ 2) ≤ β * t ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hβupper hx
    simpa only [one_mul] using hh
  have hβx0 : 0 ≤ β * (β * t ^ 2) := mul_nonneg hβ hx
  constructor
  · unfold scalarCoefficientA
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    apply abs_le.mpr
    constructor <;> nlinarith only [hβx, hβx0, sq_nonneg (β * t ^ 2 - 1), sq_nonneg (β * t ^ 2)]
  · have hβ2 : β ^ 2 ≤ 1 := by nlinarith only [hβ, hβupper]
    have ht3 : β ^ 2 * |t| ^ 3 ≤ 1 + (β * t ^ 2) ^ 2 := by
      by_cases ht : |t| ≤ 1
      · have hh : |t| ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg t) ht 3
        have hm := mul_le_mul hβ2 hh (pow_nonneg (abs_nonneg t) 3) (by norm_num : (0 : ℝ) ≤ 1)
        nlinarith only [hm, sq_nonneg (β * t ^ 2)]
      · have hh : |t| ^ 3 ≤ |t| ^ 4 := pow_le_pow_right₀ (le_of_not_ge ht) (by decide)
        have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg β)
        have ht4 : |t| ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
        rw [ht4] at hm
        nlinarith only [hm]
    unfold scalarCoefficientB
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (sq_nonneg β), abs_pow, abs_of_pos hD, div_le_iff₀ hD]
    nlinarith only [ht3]

theorem continuous_scalarVectorField (β : ℝ) : Continuous (uncurry (scalarVectorField β)) := by
  have hden : ∀ p : ℝ × (ℝ × ℝ), 1 + (β * p.1 ^ 2) ^ 2 ≠ 0 := by intro p; positivity
  unfold scalarVectorField scalarCoefficientA scalarCoefficientB Function.uncurry
  fun_prop

theorem lipschitz_scalarVectorField
    {β : ℝ} (hβ : 0 ≤ β) (hβupper : β ≤ 1) (t : ℝ) :
    LipschitzWith 7 (scalarVectorField β t) := by
  obtain ⟨ha, hb⟩ := scalar_coefficient_bounds (t := t) hβ hβupper
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hfst : |x.1 - y.1| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hsnd : |x.2 - y.2| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_right _ _
  change max (dist x.2 y.2)
    (dist (scalarCoefficientA β t * x.1 + scalarCoefficientB β t * x.2)
      (scalarCoefficientA β t * y.1 + scalarCoefficientB β t * y.2)) ≤ (7 : ℝ) * dist x y
  apply max_le
  · rw [Real.dist_eq]
    nlinarith only [hsnd, dist_nonneg (x := x) (y := y)]
  · rw [Real.dist_eq]
    have h₁ := mul_le_mul ha hfst (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
    have h₂ := mul_le_mul hb hsnd (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    have hh := abs_add_le (scalarCoefficientA β t * (x.1 - y.1))
      (scalarCoefficientB β t * (x.2 - y.2))
    rw [abs_mul, abs_mul] at hh
    have hid : scalarCoefficientA β t * x.1 + scalarCoefficientB β t * x.2 -
        (scalarCoefficientA β t * y.1 + scalarCoefficientB β t * y.2) =
        scalarCoefficientA β t * (x.1 - y.1) + scalarCoefficientB β t * (x.2 - y.2) := by ring
    rw [hid]
    nlinarith only [h₁, h₂, hh]

/-- Global construction of equation (30) for arbitrary real initial data. -/
theorem equation30_exists_global
    {β : ℝ} (hβ : 0 ≤ β) (hβupper : β ≤ 1) (v₀ v₁ : ℝ) :
    ∃ V V₁ : ℝ → ℝ, V 0 = v₀ ∧ V₁ 0 = v₁ ∧
      (∀ t, HasDerivAt V (V₁ t) t) ∧
      (∀ t, HasDerivAt (fun s => (1 + (β * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - β * (β * t ^ 2)) * V t) t) := by
  obtain ⟨u, hu0, hud⟩ := exists_global_solution (continuous_scalarVectorField β)
    (lipschitz_scalarVectorField hβ hβupper) (v₀, v₁)
  let V : ℝ → ℝ := fun t => (u t).1
  let V₁ : ℝ → ℝ := fun t => (u t).2
  refine ⟨V, V₁, ?_, ?_, ?_, ?_⟩
  · exact congrArg Prod.fst hu0
  · exact congrArg Prod.snd hu0
  · intro t
    exact (hud t).fst
  · intro t
    have hV₁ := (hud t).snd
    have hD : HasDerivAt (fun s : ℝ => 1 + (β * s ^ 2) ^ 2) (4 * β ^ 2 * t ^ 3) t := by
      convert! ((((hasDerivAt_id t).pow 2).const_mul β).pow 2).const_add 1 using 1
      simp only [Pi.pow_apply, id_eq]
      ring
    have hden : 1 + (β * t ^ 2) ^ 2 ≠ 0 := by positivity
    apply (hD.mul hV₁).congr_deriv
    dsimp [scalarVectorField, scalarCoefficientA, scalarCoefficientB, V, V₁]
    field_simp
    ring

/-- A constructed primary scalar solution has the exponential growth,
positivity, and uniform logarithmic-slope properties used in the source.
There is no solution-existence hypothesis in this statement. -/
theorem equation30_exists_growing_primary
    {ε lam : ℝ} (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hlam : 0 ≤ lam) :
    ∃ V V₁ : ℝ → ℝ, V 0 = 1 ∧ V₁ 0 = lam ∧
      (∀ t, HasDerivAt V (V₁ t) t) ∧
      (∀ t, HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t) ∧
      Real.exp (1 / (4 * ε)) ≤ V (1 / ε) ∧
      (∀ t, 0 ≤ t → 0 < V t) ∧
      (∀ t, 1 ≤ t → |V₁ t / V t| ≤ 4) ∧
      (∀ y, 0 < y → y ≤ 1 / 2 →
        let z := -ε * EulerPacketGrowth.invertedScalarDeriv ε V V₁ y /
          EulerPacketGrowth.invertedScalar ε V y
        |z ^ 2 - 2 / (1 + y ^ 4)| ≤ 360 * ε) := by
  have hβ : ε ^ 2 ≤ 1 := by nlinarith only [hε, hεsmall]
  obtain ⟨V, V₁, hV0, hV₁0, hV, hflux⟩ := equation30_exists_global (sq_nonneg ε) hβ 1 lam
  have hV₁0pos : 0 ≤ V₁ 0 := by rw [hV₁0]; exact hlam
  have hgrowth := EulerPacketGrowth.equation30_endpoint_exponential (sq_pos_of_pos hε)
    (by nlinarith only [hε, hεsmall] : ε ^ 2 ≤ 1 / 16)
    (fun t _ => hV t) (fun t _ => hflux t) hV0 hV₁0pos
  rw [Real.sqrt_sq hε.le] at hgrowth
  refine ⟨V, V₁, hV0, hV₁0, hV, hflux, hgrowth, ?_, ?_, ?_⟩
  · exact EulerPacketGrowth.equation30_global_positive hε hεsmall
      (fun t _ => hV t) (fun t _ => hflux t) hV0 hV₁0pos
  · exact EulerPacketFrameStability.equation30_primary_logderivative_bound hε hεsmall
      (fun t _ => hV t) (fun t _ => hflux t) hV0 hV₁0pos
  · exact EulerPacketGrowth.equation30_inverted_riccati_error hε hεsmall
      (fun t _ => hV t) (fun t _ => hflux t) hV0 hV₁0pos

/-- Construction of the two exact fundamental solutions required by the
relative propagator and Duhamel estimates. -/
theorem equation30_exists_fundamental_system
    {β : ℝ} (hβ : 0 ≤ β) (hβupper : β ≤ 1) :
    ∃ F F₁ G G₁ : ℝ → ℝ,
      F 0 = 1 ∧ F₁ 0 = 0 ∧ G 0 = 0 ∧ G₁ 0 = 1 ∧
      (∀ t, HasDerivAt F (F₁ t) t) ∧
      (∀ t, HasDerivAt G (G₁ t) t) ∧
      (∀ t, HasDerivAt (fun s => (1 + (β * s ^ 2) ^ 2) * F₁ s)
        (2 * (1 - β * (β * t ^ 2)) * F t) t) ∧
      (∀ t, HasDerivAt (fun s => (1 + (β * s ^ 2) ^ 2) * G₁ s)
        (2 * (1 - β * (β * t ^ 2)) * G t) t) := by
  obtain ⟨F, F₁, hF0, hF₁0, hF, hfluxF⟩ := equation30_exists_global hβ hβupper 1 0
  obtain ⟨G, G₁, hG0, hG₁0, hG, hfluxG⟩ := equation30_exists_global hβ hβupper 0 1
  exact ⟨F, F₁, G, G₁, hF0, hF₁0, hG0, hG₁0, hF, hG, hfluxF, hfluxG⟩

end EulerPacketExistence

end

section

open Set

namespace EulerPacketStage

open Real EulerPacketGrowth EulerPacketRay EulerPacketBridge EulerPacketFrameStability
  EulerPacketFrameRenewal EulerPacketFrameQuantitative EulerPacketExistence

/-- Absolute relative-stability constant obtained from the propagator
bound and the primary-solution lower comparison. -/
noncomputable def stabilityConstant : ℝ := 320000000 * exp 6

theorem stabilityConstant_ge : 320000000 ≤ stabilityConstant := by
  have hh : (1 : ℝ) ≤ exp 6 := one_le_exp_iff.mpr (by norm_num)
  unfold stabilityConstant
  nlinarith only [hh]

/-- The controlled velocity system has an exact scalar comparison
solution, constructed from the axioms rather than supplied as a hypothesis. -/
theorem controlled_stage_references
    {σ Θ T e ε lam : ℝ} {U V P Q N : ℝ → ℝ} {R A C : ℝ → Fin 3 → Fin 3 → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 ≤ T) (hT : T ≤ Θ) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hlam : 0 ≤ lam) (hsmall : 1000000 * stabilityConstant * e * Θ ^ 40 ≤ 1)
    (hRc : ∀ i j, ContinuousOn (fun t => R t i j) (Icc 0 T))
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hCc : ∀ i j, ContinuousOn (fun t => C t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P
      (R t 0 0 * P t + R t 0 1 * Q t + R t 0 2 * N t) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q
      (R t 1 0 * P t + R t 1 1 * Q t + R t 1 2 * N t) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivAt N
      (R t 2 0 * P t + R t 2 1 * Q t + R t 2 2 * N t) t)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U
      (velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V
      (velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) t)
    (hRclose : ∀ t ∈ Icc 0 T, ∀ i j, |R t i j - idealRayEntry (σ ^ 2) i j| ≤ 4 * e)
    (hAclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j - idealVelocityEntry (σ ^ 2) i j| ≤ 3 * e)
    (hCclose : ∀ t ∈ Icc 0 T, ∀ i j, |C t i j - idealUnprojectedEntry i j| ≤ 5 * e)
    (hrayInitial : norm3 (P 0) (Q 0) (N 0 - 1) ≤ e)
    (hU0 : U 0 = -lam) (hV0 : V 0 = 1) :
    ∃ F F₁ Z Z₁ : ℝ → ℝ,
      F 0 = 1 ∧ F₁ 0 = 0 ∧ Z 0 = 1 ∧ Z₁ 0 = lam ∧
      (∀ t, HasDerivAt F (F₁ t) t) ∧ (∀ t, HasDerivAt Z (Z₁ t) t) ∧
      (∀ t, HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * F₁ s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * F t) t) ∧
      (∀ t, HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t) ∧
      (∀ t ∈ Icc 0 T, |V t - Z t| + |U t + Z₁ t| ≤
        160000000 * e * Θ ^ 29 * (1 + lam) * F t) ∧
      (∀ t ∈ Icc 1 T, 0 < V t ∧
        |V t / Z t - 1| ≤ stabilityConstant * e * Θ ^ 29 ∧
        |U t / V t + Z₁ t / Z t| ≤ 10 * (stabilityConstant * e * Θ ^ 29)) := by
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  obtain ⟨F, F₁, G, G₁, hF0, hF₁0, _, hG₁0, hF, hG, hfluxF, hfluxG⟩ :=
    equation30_exists_fundamental_system (sq_nonneg σ) hσ2
  obtain ⟨Z, Z₁, hZ0, hZ₁0, hZ, hfluxZ⟩ := equation30_exists_global (sq_nonneg σ) hσ2 1 lam
  have hK := stabilityConstant_ge
  have hΘ0 : 0 ≤ Θ := by linarith
  have hpow21 : Θ ^ 21 ≤ Θ ^ 40 := pow_le_pow_right₀ hΘ (by decide)
  have hpow29 : Θ ^ 29 ≤ Θ ^ 40 := pow_le_pow_right₀ hΘ (by decide)
  have hsmallODE : 8000000 * e * Θ ^ 21 ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hpow21 he
    have hKmul := mul_nonneg (show 0 ≤ stabilityConstant - 8 by linarith)
      (mul_nonneg he (pow_nonneg hΘ0 40))
    nlinarith only [hsmall, hm, hKmul]
  have herror := controlled_velocity_relative_error hσ hσsmall hΘ hT0 hT he hε hεe hlam hsmallODE
    (fun t _ => hF t) (fun t _ => hG t) (fun t _ => hfluxF t) (fun t _ => hfluxG t)
    hF0 hF₁0 hG₁0 hRc hAc hCc hP hQ hN hU hV hRclose hAclose hCclose
    (fun t _ => hZ t) (fun t _ => hfluxZ t) hrayInitial hU0 hV0 hZ0 hZ₁0
  refine ⟨F, F₁, Z, Z₁, hF0, hF₁0, hZ0, hZ₁0, hF, hZ, hfluxF, hfluxZ, herror, ?_⟩
  intro t ht
  let δ := 160000000 * e * Θ ^ 29
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hrelSmall : 4 * exp 6 * δ ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hpow29 (by positivity : 0 ≤ stabilityConstant * e)
    have hn : 0 ≤ stabilityConstant * e * Θ ^ 40 := by positivity
    dsimp [δ]
    unfold stabilityConstant at hm hn hsmall
    nlinarith only [hm, hn, hsmall]
  have herror' : |V t - Z t| + |U t + Z₁ t| ≤ δ * (1 + lam) * F t :=
    herror t ⟨by linarith [ht.1], ht.2⟩
  have hc := equation30_relative_state_consequences hσ hσsmall hlam ht.1 hδ hrelSmall
    (fun t _ => hF t) (fun t _ => hZ t) (fun t _ => hfluxF t) (fun t _ => hfluxZ t)
    hF0 hF₁0 hZ0 hZ₁0 herror'
  refine ⟨hc.1, ?_, ?_⟩
  · dsimp [δ] at hc
    unfold stabilityConstant
    nlinarith only [hc.2.1]
  · dsimp [δ] at hc
    unfold stabilityConstant
    nlinarith only [hc.2.2]

/-- Early forward amplitudes are exponentially small relative to target
amplitude, with the initial slope cancelling from the estimate.  This is
the finite-ODE amplification mechanism underlying equation (36). -/
theorem early_forward_exponential_suppression
    {σ Θ T lam δ : ℝ} {F F₁ Z Z₁ U V : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (_hΘ : 1 ≤ Θ) (hT : T ≤ Θ)
    (hTtarget : 1 / σ ≤ T) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hδsmall : 4 * exp 6 * δ ≤ 1)
    (hF : ∀ t, HasDerivAt F (F₁ t) t) (hZ : ∀ t, HasDerivAt Z (Z₁ t) t)
    (hfluxF : ∀ t, HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * F₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * F t) t)
    (hfluxZ : ∀ t, HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam)
    (herror : ∀ t ∈ Icc 0 T, |V t - Z t| + |U t + Z₁ t| ≤ δ * (1 + lam) * F t) :
    0 < V T ∧ ∀ s ∈ Icc 0 1,
      (|U s| + |V s|) / V T ≤ 84 * exp 9 * Θ * exp (-(1 / (4 * σ))) := by
  have hσne : σ ≠ 0 := ne_of_gt hσ
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 1 / σ) hTtarget
  have hT1 : 1 ≤ T := by
    have hh := (div_le_iff₀ hσ).mp hTtarget
    nlinarith only [hh, hσ, hσsmall, hTpos]
  have hx : 1 ≤ σ * T := by
    have hh := (div_le_iff₀ hσ).mp hTtarget
    nlinarith only [hh]
  have hxpos : 0 < σ * T := by positivity
  have hF₁0pos : 0 ≤ F₁ 0 := by rw [hF₁0]
  have hZ₁0pos : 0 ≤ Z₁ 0 := by rw [hZ₁0]; exact hlam
  have hZpos := equation30_global_positive hσ hσsmall (fun t _ => hZ t)
    (fun t _ => hfluxZ t) hZ0 hZ₁0pos T hTpos.le
  have hc := equation30_relative_state_consequences hσ hσsmall hlam hT1 hδ hδsmall
    (fun t _ => hF t) (fun t _ => hZ t) (fun t _ => hfluxF t) (fun t _ => hfluxZ t)
    hF0 hF₁0 hZ0 hZ₁0 (herror T ⟨hTpos.le, le_rfl⟩)
  have hVpos := hc.1
  have hVlower : Z T / 2 ≤ V T := by
    have hh := (abs_le.mp hc.2.1).1
    have hη : 2 * exp 6 * δ ≤ 1 / 2 := by nlinarith only [hδsmall]
    have hratio : (1 : ℝ) / 2 ≤ V T / Z T := by nlinarith only [hh, hη]
    have hm := (le_div_iff₀ hZpos).mp hratio
    nlinarith only [hm]
  have hZlower := equation30_slope_uniform_lower hσ hσsmall hlam
    (fun t _ => hF t) (fun t _ => hZ t) (fun t _ => hfluxF t) (fun t _ => hfluxZ t)
    hF0 hF₁0 hZ0 hZ₁0 T hT1
  have hgrowth := equation30_endpoint_exponential (sq_pos_of_pos hσ)
    (by nlinarith only [hσ, hσsmall] : σ ^ 2 ≤ 1 / 16)
    (fun t _ => hF t) (fun t _ => hfluxF t) hF0 hF₁0pos
  rw [sqrt_sq hσ.le] at hgrowth
  have hpost := (equation30_post_inversion_lower hσ hσsmall
    (fun t _ => hF t) (fun t _ => hfluxF t) hF0 hF₁0pos (σ * T) hx).1
  rw [mul_div_cancel_left₀ T hσne] at hpost
  have hFtarget : exp (1 / (4 * σ)) ≤ (σ * T) * F T := by
    have hh := (div_le_iff₀ hxpos).mp hpost
    nlinarith only [hgrowth, hh]
  have hexp6 : 0 < exp (6 : ℝ) := exp_pos _
  have hZscaled : (1 + lam) * F T ≤ 2 * exp 6 * Z T := by
    have hm := mul_le_mul_of_nonneg_left hZlower (by positivity : 0 ≤ 2 * exp (6 : ℝ))
    have hid : (2 * exp 6) * (((1 + lam) / (2 * exp 6)) * F T) = (1 + lam) * F T := by field_simp
    rw [hid] at hm
    nlinarith only [hm]
  have htarget : (1 + lam) * exp (1 / (4 * σ)) ≤ 4 * exp 6 * (σ * T) * V T := by
    have h₁ := mul_le_mul_of_nonneg_left hFtarget (by positivity : 0 ≤ 1 + lam)
    have h₂ := mul_le_mul_of_nonneg_left hZscaled hxpos.le
    have h₃ := mul_le_mul_of_nonneg_left hVlower (by positivity : 0 ≤ 4 * exp 6 * (σ * T))
    nlinarith only [h₁, h₂, h₃]
  refine ⟨hVpos, ?_⟩
  intro s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hT1⟩
  have hFpos := equation30_global_positive hσ hσsmall (fun t _ => hF t)
    (fun t _ => hfluxF t) hF0 hF₁0pos s hs.1
  have hFsmall := equation30_zero_slope_prefix_upper hσ hσsmall
    (fun t _ => hF t) (fun t _ => hfluxF t) hF0 hF₁0 s hs
  have hZstate := equation30_relative_propagator hσ hσsmall (by norm_num : (1 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 0) hs.1 hs.2
    (fun t _ => hF t) (fun t _ => hfluxF t) hF0 hF₁0 (fun t _ => hZ t) (fun t _ => hfluxZ t)
  simp only [hF0, hZ0, hZ₁0, one_pow, div_one, abs_one, abs_of_nonneg hlam, mul_one] at hZstate
  have hδ1 : δ ≤ 1 := by
    have hh : (1 : ℝ) ≤ exp 6 := one_le_exp_iff.mpr (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hh hδ
    nlinarith only [hm, hδsmall]
  have hUtri := abs_add_le (U s + Z₁ s) (-Z₁ s)
  have hVtri := abs_add_le (V s - Z s) (Z s)
  rw [abs_neg] at hUtri
  have hUid : U s + Z₁ s + -Z₁ s = U s := by ring
  have hVid : V s - Z s + Z s = V s := by ring
  rw [hUid] at hUtri
  rw [hVid] at hVtri
  have hnorm : |U s| + |V s| ≤ 21 * exp 3 * (1 + lam) := by
    have herr := herror s hsT
    have hmδ := mul_le_mul_of_nonneg_right hδ1 (by positivity : 0 ≤ (1 + lam) * F s)
    have hmF := mul_le_mul_of_nonneg_right hFsmall (by positivity : 0 ≤ 21 * (1 + lam))
    nlinarith only [hUtri, hVtri, herr, hZstate, hmδ, hmF]
  have hscaled := mul_le_mul_of_nonneg_left htarget
    (by positivity : 0 ≤ 21 * exp 3 * exp (-(1 / (4 * σ))))
  have hexpCancel : exp (-(1 / (4 * σ))) * exp (1 / (4 * σ)) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hexp9 : exp (9 : ℝ) = exp 3 * exp 6 := by rw [← exp_add]; norm_num
  have hscaled' : 21 * exp 3 * (1 + lam) ≤ 84 * exp 9 * (σ * T) * exp (-(1 / (4 * σ))) * V T := by
    have hid : (21 * exp 3 * exp (-(1 / (4 * σ)))) * ((1 + lam) * exp (1 / (4 * σ))) =
        21 * exp 3 * (1 + lam) := by
      calc
        _ = (21 * exp 3 * (1 + lam)) * (exp (-(1 / (4 * σ))) * exp (1 / (4 * σ))) := by ring
        _ = _ := by rw [hexpCancel, mul_one]
    rw [hid] at hscaled
    rw [hexp9]
    nlinarith only [hscaled]
  have hxΘ : σ * T ≤ Θ := by
    have hm := mul_le_mul_of_nonneg_right (show σ ≤ 1 by linarith) hTpos.le
    nlinarith only [hm, hT]
  have hmΘ := mul_le_mul_of_nonneg_right hxΘ
    (by positivity : 0 ≤ 84 * exp 9 * exp (-(1 / (4 * σ))) * V T)
  apply (div_le_iff₀ hVpos).mpr
  nlinarith only [hnorm, hscaled', hmΘ]

end EulerPacketStage

end

section

open Set

namespace EulerPacketCoefficientControl

open Real EulerPacketGrowth EulerPacketPerturbation EulerPacketRay EulerPacketStage

/-- A derivative bound controls the change of a scalar coefficient on
the entire finite time interval. -/
theorem motion_displacement_bound
    {Θ L : ℝ} {f f₁ : ℝ → ℝ} (_hΘ : 0 ≤ Θ) (hL : 0 ≤ L)
    (hf : ∀ t ∈ Icc 0 Θ, HasDerivAt f (f₁ t) t)
    (hb : ∀ t ∈ Icc 0 Θ, |f₁ t| ≤ L) :
    ∀ t ∈ Icc 0 Θ, |f t - f 0| ≤ L * Θ := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hb t (Ico_subset_Icc_self ht))
  intro t ht
  have h := hh t ht
  simp only [Real.norm_eq_abs, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht.2 hL)

/-- A multiplicative differential bound keeps the normalized shear near
one.  Positivity or an a priori shear bound is not assumed. -/
theorem multiplicative_motion_bound
    {Θ k : ℝ} {H H₁ : ℝ → ℝ}
    (hΘ : 0 ≤ Θ) (hk : 0 ≤ k) (hsmall : k * Θ ≤ 1 / 2)
    (hH : ∀ t ∈ Icc 0 Θ, HasDerivAt H (H₁ t) t)
    (hH0 : H 0 = 1) (hb : ∀ t ∈ Icc 0 Θ, |H₁ t| ≤ k * |H t|) :
    ∀ t ∈ Icc 0 Θ, |H t| ≤ 2 ∧ |H t - 1| ≤ 2 * k * Θ := by
  have hc : ContinuousOn H (Icc 0 Θ) := fun t ht => (hH t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hci, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hΘ⟩⟩ hc.abs
  have hbound : ∀ t ∈ Icc 0 Θ, |H₁ t| ≤ k * |H c| := by
    intro t ht
    exact (hb t ht).trans (mul_le_mul_of_nonneg_left (hmax ht) hk)
  have hdiff := motion_displacement_bound hΘ (mul_nonneg hk (abs_nonneg _)) hH hbound
  have hcdiff := hdiff c hci
  rw [hH0] at hcdiff
  have htri := abs_add_le (H c - 1) 1
  norm_num at htri
  have hscaled := mul_le_mul_of_nonneg_right hsmall (abs_nonneg (H c))
  have hM : |H c| ≤ 2 := by nlinarith only [hcdiff, htri, hscaled]
  intro t ht
  refine ⟨(hmax ht).trans hM, ?_⟩
  have hh := hdiff t ht
  rw [hH0] at hh
  have hm := mul_le_mul_of_nonneg_right hM (mul_nonneg hk hΘ)
  nlinarith only [hh, hm]

/-- Raw moving-frame coefficient motion implies the normalized error
bounds used in the ray and velocity reductions. -/
theorem normalized_motion_errors
    {a ε Θ G d β : ℝ} {B E : ℝ → Fin 3 → Fin 3 → ℝ}
    {h h₁ b₁ k₁ : ℝ → ℝ}
    (ha : 1 / 2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hsmall : 16 * (ε * Θ * G ^ 2 + d) ≤ 1)
    (hB : ∀ t ∈ Icc 0 Θ, ∀ i j, |B t i j| ≤ G)
    (hE : ∀ t ∈ Icc 0 Θ, ∀ i j, |E t i j| ≤ d)
    (hb : ∀ t ∈ Icc 0 Θ, HasDerivAt (fun s => B s 0 1) (b₁ t) t)
    (hk : ∀ t ∈ Icc 0 Θ, HasDerivAt (fun s => B s 2 1) (k₁ t) t)
    (hbBound : ∀ t ∈ Icc 0 Θ, |b₁ t| ≤ 2 * ε * G ^ 2)
    (hkBound : ∀ t ∈ Icc 0 Θ, |k₁ t| ≤ 2 * ε * G ^ 2)
    (hShear : ∀ t ∈ Icc 0 Θ, HasDerivAt h (h₁ t) t)
    (hShearBound : ∀ t ∈ Icc 0 Θ, |h₁ t| ≤ (4 * ε * G) * |h t|)
    (hb0 : B 0 0 1 = a) (hk0 : B 0 2 1 = a * β) (hh0 : h 0 = a / ε ^ 2) :
    let e := 16 * (ε * Θ * G ^ 2 + d)
    ε ≤ e ∧ ∀ t ∈ Icc 0 Θ,
      (∀ i j, |ε * B t i j / a| ≤ e) ∧
      (∀ i j, |E t i j / a| ≤ e) ∧
      |ε ^ 2 * h t / a - 1| ≤ e ∧
      |B t 0 1 / a - 1| ≤ e ∧ |B t 2 1 / a - β| ≤ e := by
  let e := 16 * (ε * Θ * G ^ 2 + d)
  have haPos : 0 < a := by linarith
  have haNe : a ≠ 0 := ne_of_gt haPos
  have hεNe : ε ≠ 0 := ne_of_gt hε
  have hΘ0 : 0 ≤ Θ := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hG2 : G ≤ G ^ 2 := by nlinarith only [hG]
  have hΘG2 : G ^ 2 ≤ Θ * G ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hΘ (sq_nonneg G)
    nlinarith only [hh]
  have hεG : ε * G ≤ ε * Θ * G ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left (hG2.trans hΘG2) hε.le
    nlinarith only [hh]
  have hεBase : ε ≤ ε * Θ * G ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hG hε.le
    nlinarith only [hh, hεG]
  have hbase0 : 0 ≤ ε * Θ * G ^ 2 := by positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hεe : ε ≤ e := by dsimp [e]; nlinarith only [hεBase, hd, hε]
  have hShearSmall : (4 * ε * G) * Θ ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_left hG2 (by positivity : 0 ≤ ε * Θ)
    nlinarith only [hh, hsmall, hd]
  let H : ℝ → ℝ := fun t => ε ^ 2 * h t / a
  let H₁ : ℝ → ℝ := fun t => ε ^ 2 * h₁ t / a
  have hH : ∀ t ∈ Icc 0 Θ, HasDerivAt H (H₁ t) t := by
    intro t ht
    exact ((hShear t ht).const_mul (ε ^ 2)).div_const a
  have hH0 : H 0 = 1 := by dsimp [H]; rw [hh0]; field_simp
  have hHbound : ∀ t ∈ Icc 0 Θ, |H₁ t| ≤ (4 * ε * G) * |H t| := by
    intro t ht
    have hm := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hShearBound t ht) (sq_nonneg ε)) haPos.le
    dsimp [H₁, H]
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_pos haPos,
      abs_div, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_pos haPos]
    convert! hm using 1
    ring
  have hHclose := multiplicative_motion_bound hΘ0 (by positivity : 0 ≤ 4 * ε * G)
    hShearSmall hH hH0 hHbound
  have hBclose := motion_displacement_bound hΘ0 (by positivity : 0 ≤ 2 * ε * G ^ 2) hb hbBound
  have hKclose := motion_displacement_bound hΘ0 (by positivity : 0 ≤ 2 * ε * G ^ 2) hk hkBound
  refine ⟨hεe, ?_⟩
  intro t ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [abs_div, abs_mul, abs_of_pos hε, abs_of_pos haPos, div_le_iff₀ haPos]
    have hm := mul_le_mul_of_nonneg_left (hB t ht i j) hε.le
    have heA := mul_le_mul_of_nonneg_left ha he
    dsimp [e] at heA ⊢
    nlinarith only [hm, heA, hεG, hd, hbase0]
  · intro i j
    rw [abs_div, abs_of_pos haPos, div_le_iff₀ haPos]
    have heA := mul_le_mul_of_nonneg_left ha he
    have hbb := hE t ht i j
    have hpos : 0 ≤ ε * Θ * G ^ 2 := by positivity
    dsimp [e] at heA ⊢
    nlinarith only [hbb, heA, hpos, hd]
  · have hh := (hHclose t ht).2
    have hm := mul_le_mul_of_nonneg_left hG2 (by positivity : 0 ≤ ε * Θ)
    dsimp [H, e] at hh ⊢
    nlinarith only [hh, hm, hd, hbase0]
  · have hh := hBclose t ht
    rw [hb0] at hh
    have hid : B t 0 1 / a - 1 = (B t 0 1 - a) / a := by field_simp
    rw [hid, abs_div, abs_of_pos haPos, div_le_iff₀ haPos]
    have heA := mul_le_mul_of_nonneg_left ha he
    have hpos : 0 ≤ ε * Θ * G ^ 2 := by positivity
    dsimp [e] at heA ⊢
    nlinarith only [hh, heA, hd, hpos]
  · have hh := hKclose t ht
    rw [hk0] at hh
    have hid : B t 2 1 / a - β = (B t 2 1 - a * β) / a := by field_simp
    rw [hid, abs_div, abs_of_pos haPos, div_le_iff₀ haPos]
    have heA := mul_le_mul_of_nonneg_left ha he
    have hpos : 0 ≤ ε * Θ * G ^ 2 := by positivity
    dsimp [e] at heA ⊢
    nlinarith only [hh, heA, hd, hpos]

/-- The exact raw moving-frame matrices satisfy the coefficient-error
hypotheses of the controlled-stage theorem. -/
theorem raw_frame_matrix_errors
    {a ε e β h : ℝ} {B E : Fin 3 → Fin 3 → ℝ}
    (ha : a ≠ 0) (hε : 0 < ε) (hεe : ε ≤ e) (he : 0 ≤ e) (heSmall : e ≤ 1)
    (hB : ∀ i j, |ε * B i j / a| ≤ e) (hE : ∀ i j, |E i j / a| ≤ e)
    (hH : |ε ^ 2 * h / a - 1| ≤ e) (hα : |B 0 1 / a - 1| ≤ e)
    (hκ : |B 2 1 / a - β| ≤ e) :
    (∀ i j, |scaledRayEntry a ε (parentEntry B E h) (frameSkew B) i j - idealRayEntry β i j| ≤ 4 * e) ∧
    (∀ i j, |scaledVelocityEntry a ε (parentEntry B E h) i j - idealVelocityEntry β i j| ≤ 3 * e) ∧
    (∀ j,
      |scaledVelocityEntry a ε (fun i j => parentEntry B E h i j + frameSkew B i j) 0 j -
        idealUnprojectedEntry 0 j| ≤ 5 * e ∧
      |scaledVelocityEntry a ε (fun i j => parentEntry B E h i j + frameSkew B i j) 1 j -
        idealUnprojectedEntry 1 j| ≤ 5 * e) := by
  have hεupper : ε ≤ 1 := hεe.trans heSmall
  refine ⟨scaled_ray_entry_error ha hε hεupper he hB hE hH hκ, ?_, ?_⟩
  · intro i j
    rw [scaled_velocity_entry_identity ha]
    exact normalized_velocity_entry_error hε.le hεupper he hB hE hH hα hκ i j
  · intro j
    have hids := scaled_unprojected_entry_identity (B := B) (E := E) (h := h) (ε := ε) ha j
    have hbound := normalized_unprojected_entry_error hε.le hεe he heSmall hB hE hH hα
    constructor
    · rw [hids.1]
      exact hbound 0 j
    · rw [hids.2]
      exact hbound 1 j

end EulerPacketCoefficientControl

end

section

open Set

namespace EulerPacketTargetCompression

open Real EulerPacketRay EulerPacketFrameRenewal EulerPacketFrameQuantitative

/-- The common `Θ^40` smallness regime guarantees every sign and
denominator condition used in the perturbed target compression estimate. -/
theorem target_compression_order40
    {β t Θ K e ε H P Q N : ℝ}
    (hβ : 0 < β) (hβupper : β ≤ 1) (ht : 0 < t) (htΘ : t ≤ Θ)
    (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e) (hH : 0 ≤ H)
    (hsmall : 1000000 * K * e * Θ ^ 40 ≤ 1) (hscale : 1 ≤ β * t ^ 2)
    (hP : |P - β * t ^ 2| ≤ 800 * e * Θ ^ 5)
    (hQ : |Q + 2 * β * t| ≤ 800 * e * Θ ^ 5)
    (hN : |N - 1| ≤ 800 * e * Θ ^ 5) :
    0 < rayDenominator ε P Q N ∧
      H * ε * Q * P / rayDenominator ε P Q N ≤ -(H * ε) / (10 * t) := by
  let ρ := 800 * e * Θ ^ 5
  let M := K * e * Θ ^ 40
  have hΘpos : 0 < Θ := by linarith
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hMb : 1000000 * M ≤ 1 := by dsimp [M]; nlinarith only [hsmall]
  have hp (n : ℕ) (hn : n ≤ 40) : e * Θ ^ n ≤ M := scaled_power_le hΘ hK he hn
  have hρsmall : ρ ≤ 1 / 2 := by
    have hh := hp 5 (by decide)
    dsimp [ρ]
    nlinarith only [hh, hMb]
  have hρΘ : ρ * Θ ≤ 1 := by
    have hh := hp 6 (by decide)
    dsimp [ρ]
    nlinarith only [hh, hMb]
  have hβtΘ : 1 ≤ β * t * Θ := by
    have hh := mul_le_mul_of_nonneg_left htΘ (mul_nonneg hβ.le ht.le)
    nlinarith only [hh, hscale]
  have hρQ : ρ ≤ β * t := by
    apply (mul_le_mul_iff_right₀ hΘpos).mp
    nlinarith only [hρΘ, hβtΘ]
  have hQ₀ : |-2 * β * t| ≤ 2 * Θ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos ht]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hh := mul_le_mul_of_nonneg_right hβupper ht.le
    have hΘ2 : Θ ≤ Θ ^ 2 := by nlinarith only [hΘ]
    nlinarith only [hh, htΘ, hΘ2]
  have hQabs : |Q| ≤ 3 * Θ ^ 2 := by
    have hh := abs_add_le (Q + 2 * β * t) (-2 * β * t)
    have hid : Q + 2 * β * t + -2 * β * t = Q := by ring
    rw [hid] at hh
    have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
    change |Q + 2 * β * t| ≤ ρ at hQ
    nlinarith only [hh, hQ, hQ₀, hρsmall, hΘ2]
  have hεQ : |ε * Q| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hε]
    have hh := mul_le_mul hεe hQabs (abs_nonneg Q) he
    have hm := hp 2 (by decide)
    nlinarith only [hh, hm, hMb]
  have hPpos : 0 < P := by
    have hh := (abs_le.mp hP).1
    change ρ ≤ 1 / 2 at hρsmall
    dsimp [ρ] at hρsmall
    nlinarith only [hh, hρsmall, hscale]
  have hDpos : 0 < rayDenominator ε P Q N := by
    unfold rayDenominator
    have hh : 0 < P ^ 2 := sq_pos_of_pos hPpos
    positivity
  exact ⟨hDpos, perturbed_target_compression hβ ht hε hH hscale hρ hρsmall hρQ hP hQ hN hεQ⟩

/-- The full parent matrix has strictly negative target-ray compression
once its shear contribution dominates the older-gradient error. -/
theorem full_target_compression_negative
    {B E : Fin 3 → Fin 3 → ℝ} {H ε P Q N G t : ℝ}
    (ht : 0 < t) (hD : 0 < rayDenominator ε P Q N)
    (hB : ∀ i j, |B i j + E i j| ≤ G)
    (hShear : H * ε * Q * P / rayDenominator ε P Q N ≤ -(H * ε) / (10 * t))
    (hdominates : 30 * G * t < H * ε) :
    quadraticForm3 (parentEntry B E H) P (ε * Q) N / rayDenominator ε P Q N < 0 := by
  have hfull := parent_ray_compression (H := H) hD hB
  have hdom : 3 * G < H * ε / (10 * t) := (lt_div_iff₀ (by positivity : 0 < 10 * t)).mpr
    (by nlinarith only [hdominates])
  rw [neg_div] at hShear
  nlinarith only [hfull, hShear, hdom]

end EulerPacketTargetCompression

end

section

/-!
Convergence estimates for the actual quadratic scale recurrence in (37).
The sequence is reindexed so that `x 0 = x_{J-1}` and
`x (n+1) = (J+n)^2 x n`; hence `J+n` is the stage index in the source.
-/

namespace EulerScale

open Filter
open scoped Topology

/-- Positivity propagates through the scale recurrence from any positive initial scale. -/
theorem quadratic_growth_pos (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    ∀ n, 0 < x n := by
  intro n
  induction n with
  | zero => exact hx0
  | succ n ih =>
      rw [hx]
      have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J + n by omega)
      positivity

/-- The reciprocal of the stage index tends to zero. -/
theorem stage_inv_tendsto_zero (J : ℕ) :
    Tendsto (fun n : ℕ => (((J + n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
  simpa only [Nat.add_comm] using
    ((tendsto_add_atTop_iff_nat J).2
      (tendsto_inv_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0)))

/-- Every fixed polynomial in the stage index divided by the scale is summable. -/
theorem polynomial_over_growth_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A : ℕ) : Summable (fun n => ((J + n : ℕ) : ℝ) ^ A / x n) := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hjp : ∀ n, (0 : ℝ) < (J + n : ℕ) := by
    intro n
    exact_mod_cast (show 0 < J + n by omega)
  have hlim : Tendsto
      (fun n : ℕ => (1 + (((J + n : ℕ) : ℝ))⁻¹) ^ A *
        ((((J + n : ℕ) : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add (stage_inv_tendsto_zero J)).pow A).mul
      ((stage_inv_tendsto_zero J).pow 2)
    simpa using h
  apply summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num)
  · exact Eventually.of_forall fun n => ne_of_gt (div_pos (pow_pos (hjp n) _) (hxp n))
  · apply hlim.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (hjp (n + 1)).le _) (hxp (n + 1)).le),
      Real.norm_of_nonneg (div_nonneg (pow_nonneg (hjp n).le _) (hxp n).le), hx]
    have hj : (((J + (n + 1) : ℕ) : ℝ)) = ((J + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hj]
    have hi : 1 + (((J + n : ℕ) : ℝ))⁻¹ =
        (((J + n : ℕ) : ℝ) + 1) / ((J + n : ℕ) : ℝ) := by
      field_simp [ne_of_gt (hjp n)]
    rw [hi, div_pow]
    field_simp [ne_of_gt (hjp n), ne_of_gt (hxp n)]

/-- A simple exponential majorization requiring no numerical approximations. -/
theorem exp_neg_le_reciprocal (t : ℝ) (ht : 0 < t) :
    Real.exp (-t) ≤ 1 / t := by
  have he : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le ht he

/-- Every exponential decay in a scale divided by a fixed natural power is summable. -/
theorem exponential_decay_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A : ℕ) (b : ℝ) (hb : 0 < b) :
    Summable (fun n => Real.exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A))) := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hs := (polynomial_over_growth_summable J hJ x hx0 hx A).mul_left (1 / b)
  apply hs.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
  intro n
  have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J + n by omega)
  have ht : 0 < b * (x n / ((J + n : ℕ) : ℝ) ^ A) :=
    mul_pos hb (div_pos (hxp n) (pow_pos hj _))
  calc
    _ = Real.exp (-(b * (x n / ((J + n : ℕ) : ℝ) ^ A))) := by congr 1; ring
    _ ≤ 1 / (b * (x n / ((J + n : ℕ) : ℝ) ^ A)) := exp_neg_le_reciprocal _ ht
    _ = (1 / b) * (((J + n : ℕ) : ℝ) ^ A / x n) := by field_simp

/-- The same decay conclusion holds for every real power, including `7/2`. -/
theorem exponential_decay_real_power_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A b : ℝ) (hb : 0 < b) :
    Summable (fun n => Real.exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt A
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  apply (exponential_decay_summable J hJ x hx0 hx N b hb).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le)
  intro n
  have hj : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
  have hjp : (0 : ℝ) < (J + n : ℕ) := lt_of_lt_of_le zero_lt_one hj
  have hpow : ((J + n : ℕ) : ℝ) ^ A ≤ ((J + n : ℕ) : ℝ) ^ N := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hj hN.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left
    (div_le_div_of_nonneg_left (hxp n).le (Real.rpow_pos_of_pos hjp A) hpow) (by linarith)

/-- The logarithm of the rapidly growing scale still has a quadratic polynomial bound. -/
theorem abs_log_growth_le (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    ∀ n, |Real.log (x n)| ≤ (|Real.log (x 0)| + 2) * ((J + n : ℕ) : ℝ) ^ 2 := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  intro n
  induction n with
  | zero =>
      simp only [Nat.add_zero]
      have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
      have hJ2 : (1 : ℝ) ≤ (J : ℝ) ^ 2 := one_le_pow₀ hJr
      calc
        _ ≤ |Real.log (x 0)| + 2 := by linarith
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hJ2 (by positivity : 0 ≤ |Real.log (x 0)| + 2)
  | succ n ih =>
      have hj1 : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
      have hjp : (0 : ℝ) < (J + n : ℕ) := lt_of_lt_of_le zero_lt_one hj1
      have hlog : 0 ≤ Real.log ((J + n : ℕ) : ℝ) := Real.log_nonneg hj1
      have hlogle : Real.log ((J + n : ℕ) : ℝ) ≤ (J + n : ℕ) :=
        (Real.log_le_sub_one_of_pos hjp).trans (by linarith)
      have hjnext : (((J + (n + 1) : ℕ) : ℝ)) = ((J + n : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hx, Real.log_mul (pow_ne_zero _ hjp.ne') (hxp n).ne', Real.log_pow]
      calc
        _ ≤ |(2 : ℝ) * Real.log ((J + n : ℕ) : ℝ)| + |Real.log (x n)| := abs_add_le _ _
        _ = 2 * Real.log ((J + n : ℕ) : ℝ) + |Real.log (x n)| := by rw [abs_of_nonneg (by positivity)]
        _ ≤ 2 * ((J + n : ℕ) : ℝ) +
            (|Real.log (x 0)| + 2) * ((J + n : ℕ) : ℝ) ^ 2 := by linarith
        _ ≤ _ := by
          rw [hjnext]
          nlinarith [abs_nonneg (Real.log (x 0)),
            mul_nonneg (abs_nonneg (Real.log (x 0))) hjp.le]

/-- Every polynomial weight times `|log x|/x` is summable. -/
theorem polynomial_log_over_growth_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A : ℕ) : Summable (fun n => ((J + n : ℕ) : ℝ) ^ A * |Real.log (x n)| / x n) := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hs := (polynomial_over_growth_summable J hJ x hx0 hx (A + 2)).mul_left
    (|Real.log (x 0)| + 2)
  apply hs.of_nonneg_of_le
    (fun n => div_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (hxp n).le)
  intro n
  have h := mul_le_mul_of_nonneg_left (abs_log_growth_le J hJ x hx0 hx n)
    (show 0 ≤ ((J + n : ℕ) : ℝ) ^ A by positivity)
  have hd := div_le_div_of_nonneg_right h (hxp n).le
  simpa only [pow_add, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hd

/-- The logarithmic term on the right side of (39) tends to zero with every fixed polynomial weight. -/
theorem polynomial_log_over_growth_tendsto_zero (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A : ℕ) :
    Tendsto (fun n => ((J + n : ℕ) : ℝ) ^ A * Real.log (x n) / x n) atTop (𝓝 0) := by
  have hs := polynomial_log_over_growth_summable J hJ x hx0 hx A
  have hn : Tendsto (fun n => -(((J + n : ℕ) : ℝ) ^ A * |Real.log (x n)| / x n))
      atTop (𝓝 0) := by simpa using hs.tendsto_atTop_zero.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hn hs.tendsto_atTop_zero
  · intro n
    have hxp := quadratic_growth_pos J hJ x hx0 hx n
    have h := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (x n)))
      (show 0 ≤ ((J + n : ℕ) : ℝ) ^ A by positivity)
    simpa only [mul_neg, neg_div] using div_le_div_of_nonneg_right h hxp.le
  · intro n
    have hxp := quadratic_growth_pos J hJ x hx0 hx n
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self (Real.log (x n))) (by positivity)) hxp.le

/-- The logarithm of the stage index is also harmless in every polynomially weighted scale sum. -/
theorem polynomial_stage_log_over_growth_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A : ℕ) :
    Summable (fun n => ((J + n : ℕ) : ℝ) ^ A * Real.log ((J + n : ℕ) : ℝ) / x n) := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hj1 : ∀ n, (1 : ℝ) ≤ (J + n : ℕ) := by
    intro n
    exact_mod_cast (show 1 ≤ J + n by omega)
  apply (polynomial_over_growth_summable J hJ x hx0 hx (A + 1)).of_nonneg_of_le
  · intro n
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (hj1 n))) (hxp n).le
  · intro n
    have hjp : (0 : ℝ) < (J + n : ℕ) := lt_of_lt_of_le zero_lt_one (hj1 n)
    have hl : Real.log ((J + n : ℕ) : ℝ) ≤ (J + n : ℕ) :=
      (Real.log_le_sub_one_of_pos hjp).trans (by linarith)
    simpa only [pow_succ] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (show 0 ≤ ((J + n : ℕ) : ℝ) ^ A by positivity)) (hxp n).le

/-- A power at least three in the denominator dominates the square from `1/log k_j`. -/
theorem stage_sq_div_real_power_tendsto_zero (J : ℕ) (hJ : 1 ≤ J)
    (A : ℝ) (hA : 3 ≤ A) :
    Tendsto (fun n : ℕ => ((J + n : ℕ) : ℝ) ^ 2 / ((J + n : ℕ) : ℝ) ^ A)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (stage_inv_tendsto_zero J)
  · intro n
    positivity
  · intro n
    have hj1 : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
    have hjp : (0 : ℝ) < (J + n : ℕ) := lt_of_lt_of_le zero_lt_one hj1
    have hp : ((J + n : ℕ) : ℝ) ^ 3 ≤ ((J + n : ℕ) : ℝ) ^ A := by
      simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hj1 hA
    calc
      _ ≤ ((J + n : ℕ) : ℝ) ^ 2 / ((J + n : ℕ) : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hjp _) hp
      _ = _ := by field_simp

/-- The previous-stage frequency and shear terms have vanishing relative logarithms. -/
theorem stage_sq_div_predecessor_power_tendsto_zero (J : ℕ) (hJ : 2 ≤ J)
    (A : ℕ) (hA : 3 ≤ A) :
    Tendsto (fun n : ℕ => ((J + n : ℕ) : ℝ) ^ 2 / ((J - 1 + n : ℕ) : ℝ) ^ A)
      atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun n : ℕ => (1 + (((J - 1 + n : ℕ) : ℝ))⁻¹) ^ 2 *
        ((((J - 1 + n : ℕ) : ℝ))⁻¹) ^ (A - 2)) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add
      (stage_inv_tendsto_zero (J - 1))).pow 2).mul
      ((stage_inv_tendsto_zero (J - 1)).pow (A - 2))
    simpa only [add_zero, one_pow, zero_pow (show A - 2 ≠ 0 by omega), mul_zero] using h
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  have hp : (0 : ℝ) < (J - 1 + n : ℕ) := by exact_mod_cast (show 0 < J - 1 + n by omega)
  have hj : (((J + n : ℕ) : ℝ)) = ((J - 1 + n : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show J + n = (J - 1 + n) + 1 by omega)
  have hi : 1 + (((J - 1 + n : ℕ) : ℝ))⁻¹ =
      (((J - 1 + n : ℕ) : ℝ) + 1) / ((J - 1 + n : ℕ) : ℝ) := by field_simp
  have hpow : ((J - 1 + n : ℕ) : ℝ) ^ A =
      ((J - 1 + n : ℕ) : ℝ) ^ 2 * ((J - 1 + n : ℕ) : ℝ) ^ (A - 2) := by
    rw [← pow_add, show 2 + (A - 2) = A by omega]
  rw [hj, hi, hpow, div_pow]
  field_simp [hp.ne']
  simp only [one_div, ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow]

/-- A finite sum of positive exponential scales has an explicit logarithmic upper bound. -/
theorem log_sum_exp_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ Real.log (∑ i, Real.exp (a i)) ∧
      Real.log (∑ i, Real.exp (a i)) ≤ Real.log (Fintype.card ι : ℝ) + ∑ i, a i := by
  classical
  have hpos : 0 < ∑ i, Real.exp (a i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos (a i)) Finset.univ_nonempty
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hone : 1 ≤ ∑ i, Real.exp (a i) :=
    (Real.one_le_exp (ha (Classical.arbitrary ι))).trans
      (Finset.single_le_sum (fun i _ => (Real.exp_pos (a i)).le) (Finset.mem_univ _))
  constructor
  · exact Real.log_nonneg hone
  · have hs : (∑ i, Real.exp (a i)) ≤ (Fintype.card ι : ℝ) * Real.exp (∑ i, a i) := by
      calc
        _ ≤ ∑ _i : ι, Real.exp (∑ i, a i) := by
          apply Finset.sum_le_sum
          intro i _hi
          exact Real.exp_monotone (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i))
        _ = _ := by simp
    calc
      _ ≤ Real.log ((Fintype.card ι : ℝ) * Real.exp (∑ i, a i)) := Real.log_le_log hpos hs
      _ = _ := by rw [Real.log_mul hcard.ne' (Real.exp_ne_zero _), Real.log_exp]

/-- Finite aggregation preserves a logarithmic scale separation proved for each explicit term. -/
theorem log_sum_exp_mul_tendsto_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℕ → ℝ) (r : ℕ → ℝ) (ha : ∀ i n, 0 ≤ a i n) (hr : ∀ n, 0 ≤ r n)
    (hrlim : Tendsto r atTop (𝓝 0))
    (halim : ∀ i, Tendsto (fun n => a i n * r n) atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (∑ i, Real.exp (a i n)) * r n) atTop (𝓝 0) := by
  classical
  have hs : Tendsto (fun n => ∑ i, a i n * r n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => halim i)
  have hu : Tendsto (fun n => (Real.log (Fintype.card ι : ℝ) + ∑ i, a i n) * r n)
      atTop (𝓝 0) := by
    have h := (hrlim.const_mul (Real.log (Fintype.card ι : ℝ))).add hs
    simpa only [mul_zero, add_zero, add_mul, Finset.sum_mul] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro n
    exact mul_nonneg (log_sum_exp_bounds (fun i => a i n) (fun i => ha i n)).1 (hr n)
  · intro n
    exact mul_le_mul_of_nonneg_right (log_sum_exp_bounds (fun i => a i n) (fun i => ha i n)).2 (hr n)

/-- A starting scale at least one stays at least one. -/
theorem quadratic_growth_one_le (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 1 ≤ x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    ∀ n, 1 ≤ x n := by
  intro n
  induction n with
  | zero => exact hx0
  | succ n ih =>
      rw [hx]
      have hj : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj) ih

/--
The logarithms of the eight terms in the source's aggregate parameter: the fixed
base constant; the previous frequency power; inverse support and spike scales;
the present and previous shears; and the present and previous geometric sizes.
-/
noncomputable def sourceParameterExponent (J : ℕ) (Cbase Cstar : ℝ) (x : ℕ → ℝ) (i : Fin 8) (n : ℕ) : ℝ :=
  ![Real.log Cbase,
    Cstar * x n / ((J - 1 + n : ℕ) : ℝ) ^ 4,
    x n / ((J + n : ℕ) : ℝ) ^ (7 / 2 : ℝ),
    x n / ((J + n : ℕ) : ℝ) ^ 3,
    x n / ((J + n : ℕ) : ℝ) ^ 5,
    x n / ((J - 1 + n : ℕ) : ℝ) ^ 7,
    Real.log (((J + n : ℕ) : ℝ) ^ 2 * x n),
    Real.log (x n)] i

/-- The sum of precisely those eight positive parameter terms. -/
noncomputable def sourceParameterAggregate (J : ℕ) (Cbase Cstar : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin 8, Real.exp (sourceParameterExponent J Cbase Cstar x i n)

theorem sourceParameterExponent_nonneg (J : ℕ) (hJ : 2 ≤ J)
    (Cbase Cstar : ℝ) (hCbase : 1 ≤ Cbase) (hCstar : 0 ≤ Cstar)
    (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    ∀ i n, 0 ≤ sourceParameterExponent J Cbase Cstar x i n := by
  intro i n
  have hxn : 1 ≤ x n := quadratic_growth_one_le J (by omega) x hx0 hx n
  have hj : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
  have hprod : 1 ≤ ((J + n : ℕ) : ℝ) ^ 2 * x n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj) hxn
  fin_cases i
  · simpa [sourceParameterExponent] using Real.log_nonneg hCbase
  · simp [sourceParameterExponent]
    positivity
  · simp [sourceParameterExponent]
    positivity
  · simp [sourceParameterExponent]
    positivity
  · simp [sourceParameterExponent]
    positivity
  · simp [sourceParameterExponent]
    positivity
  · simpa [sourceParameterExponent] using Real.log_nonneg hprod
  · simpa [sourceParameterExponent] using Real.log_nonneg hxn

/-- Every explicitly defined parameter term is negligible on the logarithmic frequency scale. -/
theorem sourceParameterExponent_relative_tendsto_zero (J : ℕ) (hJ : 2 ≤ J)
    (Cbase Cstar : ℝ) (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    ∀ i, Tendsto (fun n => sourceParameterExponent J Cbase Cstar x i n *
      (((J + n : ℕ) : ℝ) ^ 2 / x n)) atTop (𝓝 0) := by
  intro i
  have hJ1 : 1 ≤ J := by omega
  have hxp := quadratic_growth_pos J hJ1 x hx0 hx
  have hjp : ∀ n, (0 : ℝ) < (J + n : ℕ) := by
    intro n
    exact_mod_cast (show 0 < J + n by omega)
  have hlx := polynomial_log_over_growth_tendsto_zero J hJ1 x hx0 hx 2
  fin_cases i
  · simpa [sourceParameterExponent] using
      ((polynomial_over_growth_summable J hJ1 x hx0 hx 2).tendsto_atTop_zero.const_mul (Real.log Cbase))
  · have h := (stage_sq_div_predecessor_power_tendsto_zero J hJ 4 (by omega)).const_mul Cstar
    simp only [mul_zero] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    simp [sourceParameterExponent]
    field_simp [(hxp n).ne']
  · have h := stage_sq_div_real_power_tendsto_zero J hJ1 (7 / 2) (by norm_num)
    apply h.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    simp [sourceParameterExponent]
    field_simp [(hxp n).ne']
  · have h := stage_sq_div_real_power_tendsto_zero J hJ1 3 (by norm_num)
    simp only [Real.rpow_ofNat] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    simp [sourceParameterExponent]
    field_simp [(hxp n).ne']
  · have h := stage_sq_div_real_power_tendsto_zero J hJ1 5 (by norm_num)
    simp only [Real.rpow_ofNat] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    simp [sourceParameterExponent]
    field_simp [(hxp n).ne']
  · have h := stage_sq_div_predecessor_power_tendsto_zero J hJ 7 (by omega)
    apply h.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    simp [sourceParameterExponent]
    field_simp [(hxp n).ne']
  · have h := ((polynomial_stage_log_over_growth_summable J hJ1 x hx0 hx 2).tendsto_atTop_zero.const_mul 2).add hlx
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    simp [sourceParameterExponent]
    have hjp' : (0 : ℝ) < (J : ℝ) + n := by simpa using hjp n
    rw [Real.log_mul (pow_ne_zero _ hjp'.ne') (hxp n).ne', Real.log_pow]
    push_cast
    ring
  · apply hlx.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    simp [sourceParameterExponent]
    ring

/-- Expansion of the aggregate into the scales listed immediately before (39). -/
theorem sourceParameterAggregate_eq (J : ℕ) (hJ : 1 ≤ J) (Cbase Cstar : ℝ)
    (hCbase : 0 < Cbase) (x : ℕ → ℝ) (hxp : ∀ n, 0 < x n) (n : ℕ) :
    sourceParameterAggregate J Cbase Cstar x n = Cbase +
      Real.exp (Cstar * x n / ((J - 1 + n : ℕ) : ℝ) ^ 4) +
      Real.exp (x n / ((J + n : ℕ) : ℝ) ^ (7 / 2 : ℝ)) +
      Real.exp (x n / ((J + n : ℕ) : ℝ) ^ 3) +
      Real.exp (x n / ((J + n : ℕ) : ℝ) ^ 5) +
      Real.exp (x n / ((J - 1 + n : ℕ) : ℝ) ^ 7) +
      ((J + n : ℕ) : ℝ) ^ 2 * x n + x n := by
  have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J + n by omega)
  have hprod : 0 < ((J + n : ℕ) : ℝ) ^ 2 * x n := mul_pos (pow_pos hj _) (hxp n)
  have hprod' : 0 < ((J : ℝ) + n) ^ 2 * x n := by simpa using hprod
  simp [sourceParameterAggregate, sourceParameterExponent, Fin.sum_univ_succ,
    Real.exp_log hCbase, Real.exp_log (hxp n), Real.exp_log hprod']
  ring

/--
The full logarithmic separation in (39), for the explicit aggregate of all eight
scales. Its hypotheses contain only the scale recurrence and fixed positivity
conditions; the logarithmic separation is a conclusion.
-/
theorem source_parameters_separated (J : ℕ) (hJ : 2 ≤ J)
    (Cbase Cstar : ℝ) (hCbase : 1 ≤ Cbase) (hCstar : 0 ≤ Cstar)
    (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    Tendsto (fun n => Real.log (sourceParameterAggregate J Cbase Cstar x n) /
      (x n / ((J + n : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
  have hJ1 : 1 ≤ J := by omega
  have hx0p : 0 < x 0 := lt_of_lt_of_le zero_lt_one hx0
  have hxp := quadratic_growth_pos J hJ1 x hx0p hx
  have hlim := log_sum_exp_mul_tendsto_zero
    (sourceParameterExponent J Cbase Cstar x)
    (fun n => ((J + n : ℕ) : ℝ) ^ 2 / x n)
    (sourceParameterExponent_nonneg J hJ Cbase Cstar hCbase hCstar x hx0 hx)
    (fun n => div_nonneg (sq_nonneg _) (hxp n).le)
    (polynomial_over_growth_summable J hJ1 x hx0p hx 2).tendsto_atTop_zero
    (sourceParameterExponent_relative_tendsto_zero J hJ Cbase Cstar x hx0p hx)
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  dsimp only [sourceParameterAggregate]
  field_simp

/-- Exponential scale decay remains summable after a quantitatively vanishing relative error. -/
theorem perturbed_exponential_decay_summable (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ)
    (hx0 : 0 < x 0) (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A b : ℝ) (hb : 0 < b) (e : ℕ → ℝ)
    (he : Tendsto (fun n => e n / (x n / ((J + n : ℕ) : ℝ) ^ A)) atTop (𝓝 0)) :
    Summable (fun n => Real.exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A) + e n)) := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hb2 : 0 < b / 2 := by linarith
  apply (exponential_decay_real_power_summable J hJ x hx0 hx A (b / 2) hb2).of_norm_bounded_eventually_nat
  filter_upwards [he.eventually_le_const hb2] with n hn
  have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J + n by omega)
  have hy : 0 < x n / ((J + n : ℕ) : ℝ) ^ A := div_pos (hxp n) (Real.rpow_pos_of_pos hj A)
  have herror := (div_le_iff₀ hy).mp hn
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  linarith

/--
Both initial-increment exponential bounds after (22) are summable. In particular,
the mean estimate needs no extra power of the oscillation frequency.
-/
theorem initial_increment_majorants_summable (J : ℕ) (hJ : 2 ≤ J)
    (Cbase Cstar : ℝ) (hCbase : 1 ≤ Cbase) (hCstar : 0 ≤ Cstar)
    (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (m C b : ℝ) (hb : 0 < b) :
    Summable (fun n => Real.exp (-b * x n +
      m * (x n / ((J + n : ℕ) : ℝ) ^ 2) +
      m * (x n / ((J + n : ℕ) : ℝ) ^ (7 / 2 : ℝ)) +
      C * Real.log (sourceParameterAggregate J Cbase Cstar x n))) ∧
    Summable (fun n => Real.exp (-2 * (x n / ((J + n : ℕ) : ℝ) ^ 2) +
      m * (x n / ((J + n : ℕ) : ℝ) ^ (7 / 2 : ℝ)) +
      C * Real.log (sourceParameterAggregate J Cbase Cstar x n))) := by
  have hJ1 : 1 ≤ J := by omega
  have hx0p : 0 < x 0 := lt_of_lt_of_le zero_lt_one hx0
  have hxp := quadratic_growth_pos J hJ1 x hx0p hx
  have hjp : ∀ n, (0 : ℝ) < (J + n : ℕ) := by
    intro n
    exact_mod_cast (show 0 < J + n by omega)
  let e : ℕ → ℝ := fun n => m * (x n / ((J + n : ℕ) : ℝ) ^ (7 / 2 : ℝ)) +
    C * Real.log (sourceParameterAggregate J Cbase Cstar x n)
  have he : Tendsto (fun n => e n / (x n / ((J + n : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h := ((stage_sq_div_real_power_tendsto_zero J hJ1 (7 / 2) (by norm_num)).const_mul m).add
      ((source_parameters_separated J hJ Cbase Cstar hCbase hCstar x hx0 hx).const_mul C)
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    dsimp only [e]
    field_simp [(hxp n).ne', (hjp n).ne', (Real.rpow_pos_of_pos (hjp n) (7 / 2)).ne']
  have hmean : Summable (fun n => Real.exp (-2 * (x n / ((J + n : ℕ) : ℝ) ^ 2) + e n)) := by
    have h := perturbed_exponential_decay_summable J hJ1 x hx0p hx 2 2 (by norm_num) e
      (by simpa only [Real.rpow_ofNat] using he)
    simpa only [Real.rpow_ofNat] using h
  have hehigh : Tendsto
      (fun n => (m * (x n / ((J + n : ℕ) : ℝ) ^ 2) + e n) / x n) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := m)).add he).mul ((stage_inv_tendsto_zero J).pow 2)
    simp only [add_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    field_simp [(hxp n).ne', (hjp n).ne']
  have hhigh : Summable (fun n => Real.exp (-b * x n +
      (m * (x n / ((J + n : ℕ) : ℝ) ^ 2) + e n))) := by
    have h := perturbed_exponential_decay_summable J hJ1 x hx0p hx 0 b hb
      (fun n => m * (x n / ((J + n : ℕ) : ℝ) ^ 2) + e n)
      (by simpa only [Real.rpow_zero, div_one] using hehigh)
    simpa only [Real.rpow_zero, div_one] using h
  constructor
  · simpa only [e, add_assoc] using hhigh
  · simpa only [e, add_assoc] using hmean

end EulerScale

end

section

open Set Filter
open scoped Topology

namespace EulerPacketScaleGeometry

open Real EulerScale

/-- The activation-time interval in (38) follows from the two frame
invariants in (24), with the numerical constants stated in the source. -/
theorem activation_time_bounds
    {a β H x X : ℝ} (ha : 1 / 2 ≤ a) (ha₂ : a ≤ 2)
    (hH : 0 < H) (hx : 0 < x) (hX : 0 ≤ X)
    (hβx : 1 / 2 ≤ β * x ^ 2) (hβx₂ : β * x ^ 2 ≤ 2) :
    (3 * X * x / sqrt H) / 6 ≤ X / sqrt (β * a * H) ∧
      X / sqrt (β * a * H) ≤ 2 * (3 * X * x / sqrt H) / 3 := by
  have ha₀ : 0 < a := by linarith
  have hβ : 0 < β := by nlinarith only [hβx, sq_nonneg x]
  have hroot : 0 < sqrt (β * a * H) := sqrt_pos.2 (by positivity)
  have hrootH : 0 < sqrt H := sqrt_pos.2 hH
  have hs := sq_sqrt (show 0 ≤ β * a * H by positivity)
  have hsH := sq_sqrt hH.le
  have hprodLow : 1 / 4 ≤ β * x ^ 2 * a := by
    have hh := mul_le_mul hβx ha (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by positivity : 0 ≤ β * x ^ 2)
    nlinarith only [hh]
  have hprodUp : β * x ^ 2 * a ≤ 4 := by
    have hh := mul_le_mul hβx₂ ha₂ ha₀.le (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [hh]
  have hlo : sqrt H ≤ 2 * x * sqrt (β * a * H) := by
    have hh := mul_le_mul_of_nonneg_right hprodLow hH.le
    have hhroot : 0 ≤ 2 * x * sqrt (β * a * H) := by positivity
    nlinarith only [hh, hs, hsH, hhroot, hrootH]
  have hup : x * sqrt (β * a * H) ≤ 2 * sqrt H := by
    have hh := mul_le_mul_of_nonneg_right hprodUp hH.le
    have hhroot : 0 ≤ x * sqrt (β * a * H) := by positivity
    nlinarith only [hh, hs, hsH, hhroot, hrootH]
  constructor
  · have hid : 3 * X * x / sqrt H / 6 = X * x / (2 * sqrt H) := by ring
    rw [hid]
    apply (div_le_div_iff₀ (by positivity) hroot).2
    have hh := mul_le_mul_of_nonneg_left hup hX
    nlinarith only [hh]
  · have hid : 2 * (3 * X * x / sqrt H) / 3 = 2 * X * x / sqrt H := by ring
    rw [hid]
    apply (div_le_div_iff₀ hroot hrootH).2
    have hh := mul_le_mul_of_nonneg_left hlo hX
    nlinarith only [hh]

/-- A sufficiently small next time width makes the packet horizons nest. -/
theorem nested_horizon_of_width_ratio
    {t Δ W Wnext : ℝ} (hW : 0 ≤ W)
    (hΔ : Δ ≤ 2 * W / 3) (hnext : Wnext ≤ W / 2) :
    t + Δ + 2 * Wnext ≤ t + 2 * W := by linarith

/-- Powers of a shifted stage index divided by a larger predecessor
power vanish, a basic consequence of the quadratic recurrence geometry. -/
theorem stage_power_div_predecessor_power_tendsto_zero
    (J : ℕ) (hJ : 2 ≤ J) (A B : ℕ) (hAB : A < B) :
    Tendsto (fun n : ℕ => ((J + n : ℕ) : ℝ) ^ A /
      ((J - 1 + n : ℕ) : ℝ) ^ B) atTop (𝓝 0) := by
  have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).add
    (stage_inv_tendsto_zero (J - 1))).pow A).mul
    ((stage_inv_tendsto_zero (J - 1)).pow (B - A))
  simp only [add_zero, one_pow, zero_pow (show B - A ≠ 0 by omega), mul_zero] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  have hp : (0 : ℝ) < (J - 1 + n : ℕ) := by
    exact_mod_cast (show 0 < J - 1 + n by omega)
  have hj : (((J + n : ℕ) : ℝ)) = ((J - 1 + n : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show J + n = (J - 1 + n) + 1 by omega)
  have hi : 1 + (((J - 1 + n : ℕ) : ℝ))⁻¹ =
      (((J - 1 + n : ℕ) : ℝ) + 1) / ((J - 1 + n : ℕ) : ℝ) := by field_simp
  have hpw : ((J - 1 + n : ℕ) : ℝ) ^ B =
      ((J - 1 + n : ℕ) : ℝ) ^ A * ((J - 1 + n : ℕ) : ℝ) ^ (B - A) := by
    rw [← pow_add, show A + (B - A) = B by omega]
  dsimp only
  rw [hj, hi, hpw, div_pow]
  field_simp [hp.ne']
  simp only [one_div, ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow]

/-- Exponential decay on any polynomially rescaled quadratic scale
absorbs every fixed polynomial in the scale and the stage index. -/
theorem polynomial_exponential_decay_summable
    (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A p q : ℕ) (C b : ℝ) (hC : 0 < C) (hb : 0 < b) :
    Summable (fun n => C * ((J + n : ℕ) : ℝ) ^ p * (x n) ^ q *
      exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A))) := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  let e : ℕ → ℝ := fun n => log C + p * log ((J + n : ℕ) : ℝ) + q * log (x n)
  have he : Tendsto (fun n => e n / (x n / ((J + n : ℕ) : ℝ) ^ A)) atTop (𝓝 0) := by
    have h := (((polynomial_over_growth_summable J hJ x hx0 hx A).tendsto_atTop_zero.const_mul
      (log C)).add ((polynomial_stage_log_over_growth_summable J hJ x hx0 hx A).tendsto_atTop_zero.const_mul (p : ℝ))).add
      ((polynomial_log_over_growth_tendsto_zero J hJ x hx0 hx A).const_mul (q : ℝ))
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J + n by omega)
    dsimp [e]
    field_simp [(hxp n).ne', hj.ne']
  have hh := perturbed_exponential_decay_summable J hJ x hx0 hx A b hb e
    (by simpa only [rpow_natCast] using he)
  apply hh.congr
  intro n
  have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J + n by omega)
  simp only [rpow_natCast, e, exp_add, exp_log hC, exp_nat_mul,
    exp_log hj, exp_log (hxp n)]
  ring

/-- The ratio of a stage to any fixed predecessor tends to one. -/
theorem stage_div_shifted_tendsto_one (J d : ℕ) (hJ : d < J) :
    Tendsto (fun n : ℕ => ((J + n : ℕ) : ℝ) /
      ((J - d + n : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h := (stage_inv_tendsto_zero (J - d)).const_mul (d : ℝ)
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).add h
  simp only [mul_zero, add_zero] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  have hp : (0 : ℝ) < (J - d + n : ℕ) := by
    exact_mod_cast (show 0 < J - d + n by omega)
  have hj : ((J + n : ℕ) : ℝ) = ((J - d + n : ℕ) : ℝ) + d := by
    exact_mod_cast (show J + n = (J - d + n) + d by omega)
  dsimp only
  rw [hj]
  field_simp

/-- A real power below a predecessor's natural power has vanishing
ratio; this includes the source's support exponent `7/2`. -/
theorem stage_rpow_div_shifted_power_tendsto_zero
    (J d B : ℕ) (hJ : d < J) (A : ℝ) (hAB : A < B) :
    Tendsto (fun n : ℕ => ((J + n : ℕ) : ℝ) ^ A /
      ((J - d + n : ℕ) : ℝ) ^ B) atTop (𝓝 0) := by
  have hjtop : Tendsto (fun n : ℕ => ((J + n : ℕ) : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, Nat.add_comm] using tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat J)
  have hp := (tendsto_rpow_neg_atTop (sub_pos.mpr hAB)).comp hjtop
  have hh := ((stage_div_shifted_tendsto_one J d hJ).pow B).mul hp
  simp only [one_pow, mul_zero] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  have hj : (0 : ℝ) < (J + n : ℕ) := by
    exact_mod_cast (show 0 < J + n by omega)
  have hprev : (0 : ℝ) < (J - d + n : ℕ) := by
    exact_mod_cast (show 0 < J - d + n by omega)
  dsimp only [Function.comp_def]
  rw [neg_sub, rpow_sub hj, rpow_natCast, div_pow]
  field_simp

/-- Polynomial logarithms are negligible relative to `x/j^A`, for every
nonnegative real exponent `A`. -/
theorem polynomial_log_relative_tendsto_zero
    (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A C p q : ℝ) (_hA : 0 ≤ A) :
    Tendsto (fun n => (C + p * log ((J + n : ℕ) : ℝ) + q * log (x n)) /
      (x n / ((J + n : ℕ) : ℝ) ^ A)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt A
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hjp (n : ℕ) : (0 : ℝ) < (J + n : ℕ) := by
    exact_mod_cast (show 0 < J + n by omega)
  have hpoly : Tendsto (fun n => ((J + n : ℕ) : ℝ) ^ A / x n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (polynomial_over_growth_summable J hJ x hx0 hx N).tendsto_atTop_zero
    · intro n
      exact div_nonneg (rpow_nonneg (hjp n).le A) (hxp n).le
    · intro n
      apply div_le_div_of_nonneg_right _ (hxp n).le
      have hj1 : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
      simpa only [rpow_natCast] using rpow_le_rpow_of_exponent_le hj1 hN.le
  have hlogx : Tendsto (fun n => ((J + n : ℕ) : ℝ) ^ A * log (x n) / x n) atTop (𝓝 0) := by
    have hb := (polynomial_log_over_growth_summable J hJ x hx0 hx N).tendsto_atTop_zero
    apply squeeze_zero_norm' _ hb
    apply Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (rpow_nonneg (hjp n).le A),
      abs_of_pos (hxp n)]
    apply div_le_div_of_nonneg_right _ (hxp n).le
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hj1 : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
    simpa only [rpow_natCast] using rpow_le_rpow_of_exponent_le hj1 hN.le
  have hlogj : Tendsto (fun n => ((J + n : ℕ) : ℝ) ^ A * log ((J + n : ℕ) : ℝ) / x n)
      atTop (𝓝 0) := by
    have hb := (polynomial_stage_log_over_growth_summable J hJ x hx0 hx N).tendsto_atTop_zero
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    · intro n
      have hj1 : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
      exact div_nonneg (mul_nonneg (rpow_nonneg (hjp n).le A) (log_nonneg hj1)) (hxp n).le
    · intro n
      apply div_le_div_of_nonneg_right _ (hxp n).le
      have hj1 : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
      apply mul_le_mul_of_nonneg_right _ (log_nonneg hj1)
      simpa only [rpow_natCast] using rpow_le_rpow_of_exponent_le hj1 hN.le
  have hh := ((hpoly.const_mul C).add (hlogj.const_mul p)).add (hlogx.const_mul q)
  simp only [mul_zero, add_zero] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  field_simp [(hxp n).ne', (rpow_pos_of_pos (hjp n) A).ne']

/-- Explicit positive logarithmic errors from older stages are absorbed
by the source's negative exponential scale. No smallness guard is assumed. -/
theorem source_scale_exponential_summable
    (J d B : ℕ) (hJ : d < J) (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A b c C p q : ℝ) (hA : 0 ≤ A) (hAB : A < B) (hb : 0 < b) :
    Summable (fun n => exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A) +
      c * (x n / ((J - d + n : ℕ) : ℝ) ^ B) +
      C + p * log ((J + n : ℕ) : ℝ) + q * log (x n))) := by
  have hJ1 : 1 ≤ J := by omega
  have hxp := quadratic_growth_pos J hJ1 x hx0 hx
  let e : ℕ → ℝ := fun n => c * (x n / ((J - d + n : ℕ) : ℝ) ^ B) +
    C + p * log ((J + n : ℕ) : ℝ) + q * log (x n)
  have he : Tendsto (fun n => e n / (x n / ((J + n : ℕ) : ℝ) ^ A)) atTop (𝓝 0) := by
    have hh := ((stage_rpow_div_shifted_power_tendsto_zero J d B hJ A hAB).const_mul c).add
      (polynomial_log_relative_tendsto_zero J hJ1 x hx0 hx A C p q hA)
    simp only [mul_zero, add_zero] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro n
    have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J + n by omega)
    have hp : (0 : ℝ) < (J - d + n : ℕ) := by exact_mod_cast (show 0 < J - d + n by omega)
    dsimp only [e]
    field_simp [(hxp n).ne', (rpow_pos_of_pos hj A).ne', hp.ne']
    ring
  have hh := perturbed_exponential_decay_summable J hJ1 x hx0 hx A b hb e he
  simpa only [e, add_assoc] using hh

end EulerPacketScaleGeometry

end

section

open Filter
open scoped Topology

namespace EulerPacketSourceScales

open Real EulerScale EulerPacketScaleGeometry

/-- A fixed polynomial majorant for the dimensionless stage horizon. -/
noncomputable def sourceTheta (J : ℕ) (C : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  C * (1 + ((J + n : ℕ) : ℝ) ^ 2 * (x n) ^ 2)

/-- The source upper bound for the square-root inverse parent shear. -/
noncomputable def sourceEpsilon (J : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * exp (-x n / (2 * ((J - 1 + n : ℕ) : ℝ) ^ 7))

/-- The older gradient bound expressed using the quadratic recurrence. -/
noncomputable def sourceOlderGradient (J : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 + exp (x n / (((J - 1 + n : ℕ) : ℝ) ^ 2 * ((J - 2 + n : ℕ) : ℝ) ^ 7))

/-- The inverse fourth root of the preceding packet frequency. -/
noncomputable def sourcePriorError (J : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  exp (-x n / (4 * ((J - 1 + n : ℕ) : ℝ) ^ 4))

/-- The neighbor error with the support, frequency, and shear scales of (37). -/
noncomputable def sourceNeighborError (J : ℕ) (c : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  exp (-x n / ((J + n : ℕ) : ℝ) ^ (7 / 2 : ℝ) +
    c * x n / ((J - 1 + n : ℕ) : ℝ) ^ 4 +
    c * x n / ((J - 1 + n : ℕ) : ℝ) ^ 7)

/-- The full coefficient error entering the normalized ray and velocity equations. -/
noncomputable def sourceCoefficientError (J : ℕ) (C c : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  16 * (sourceEpsilon J x n * sourceTheta J C x n * sourceOlderGradient J x n ^ 2 +
    sourcePriorError J x n + sourceNeighborError J c x n)

/-- The horizon majorant is bounded by a single monomial. -/
theorem sourceTheta_bounds {J : ℕ} (hJ : 1 ≤ J) {C : ℝ} (hC : 1 ≤ C)
    {x : ℕ → ℝ} (hx : ∀ n, 1 ≤ x n) (n : ℕ) :
    1 ≤ sourceTheta J C x n ∧
      sourceTheta J C x n ≤ 2 * C * ((J + n : ℕ) : ℝ) ^ 2 * (x n) ^ 2 := by
  have hj : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
  have hjx : 1 ≤ ((J + n : ℕ) : ℝ) ^ 2 * (x n) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj) (one_le_pow₀ (hx n))
  unfold sourceTheta
  have hC₀ : 0 ≤ C := by linarith
  constructor
  · nlinarith only [hC, hjx, mul_nonneg hC₀ (by nlinarith only [hjx] :
      0 ≤ ((J + n : ℕ) : ℝ) ^ 2 * (x n) ^ 2)]
  · have hh := mul_le_mul_of_nonneg_left hjx hC₀
    nlinarith only [hh]

/-- The explicit logarithmic scale comparison also allows an arbitrary
fixed polynomial prefactor. -/
theorem polynomial_source_scale_summable
    (J d B : ℕ) (hJ : d < J) (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (A b c C : ℝ) (p q : ℕ) (hA : 0 ≤ A) (hAB : A < B) (hb : 0 < b) (hC : 0 < C) :
    Summable (fun n => C * ((J + n : ℕ) : ℝ) ^ p * (x n) ^ q *
      exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A) +
        c * (x n / ((J - d + n : ℕ) : ℝ) ^ B))) := by
  have hh := source_scale_exponential_summable J d B hJ x hx0 hx A b c (log C) p q hA hAB hb
  have hxp := quadratic_growth_pos J (by omega) x hx0 hx
  apply hh.congr
  intro n
  have hj : (0 : ℝ) < (J + n : ℕ) := by exact_mod_cast (show 0 < J + n by omega)
  simp only [exp_add, exp_log hC, exp_nat_mul, exp_log hj, exp_log (hxp n)]
  ring

/-- Every polynomially weighted neighbor error in (25) is summable. -/
theorem source_neighbor_error_summable
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (C c : ℝ) (hC : 1 ≤ C) (hc : 0 ≤ c) (A : ℕ) :
    Summable (fun n => sourceNeighborError J c x n * sourceTheta J C x n ^ A) := by
  have hJ1 : 1 ≤ J := by omega
  have hxp := quadratic_growth_pos J hJ1 x (by linarith) hx
  have hx1 := quadratic_growth_one_le J hJ1 x hx0 hx
  have hC₀ : 0 < C := by linarith
  have hsum := polynomial_source_scale_summable J 1 4 (by omega) x (by linarith) hx
    (7 / 2) 1 (2 * c) ((2 * C) ^ A) (2 * A) (2 * A)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  apply hsum.of_nonneg_of_le
  · intro n
    exact mul_nonneg (exp_pos _).le (pow_nonneg (le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx1 n).1) A)
  · intro n
    have hj : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
    have hp : (1 : ℝ) ≤ (J - 1 + n : ℕ) := by exact_mod_cast (show 1 ≤ J - 1 + n by omega)
    have hp4 : ((J - 1 + n : ℕ) : ℝ) ^ 4 ≤ ((J - 1 + n : ℕ) : ℝ) ^ 7 :=
      pow_le_pow_right₀ hp (by decide)
    have herr : sourceNeighborError J c x n ≤
        exp (-(x n / ((J + n : ℕ) : ℝ) ^ (7 / 2 : ℝ)) +
          2 * c * (x n / ((J - 1 + n : ℕ) : ℝ) ^ 4)) := by
      unfold sourceNeighborError
      apply exp_le_exp.mpr
      have hd := div_le_div_of_nonneg_left (mul_nonneg hc (hxp n).le)
        (by positivity : 0 < ((J - 1 + n : ℕ) : ℝ) ^ 4) hp4
      simp only [div_eq_mul_inv] at hd ⊢
      nlinarith only [hd]
    have hθ := pow_le_pow_left₀ (by linarith [(sourceTheta_bounds hJ1 hC hx1 n).1] :
      0 ≤ sourceTheta J C x n) (sourceTheta_bounds hJ1 hC hx1 n).2 A
    have hh := mul_le_mul herr hθ (pow_nonneg (by linarith [(sourceTheta_bounds hJ1 hC hx1 n).1]) A)
      (exp_pos _).le
    convert! hh using 1
    simp only [neg_one_mul, mul_pow, ← pow_mul]
    ring

/-- Multiplying any decaying source exponential by a fixed horizon power
preserves summability. -/
theorem theta_weighted_source_exponential_summable
    (J d B : ℕ) (hJ : d < J) (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (C a b c : ℝ) (hC : 1 ≤ C) (ha : 0 ≤ a) (haB : a < B) (hb : 0 < b) (A : ℕ) :
    Summable (fun n => sourceTheta J C x n ^ A *
      exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ a) +
        c * (x n / ((J - d + n : ℕ) : ℝ) ^ B))) := by
  have hJ1 : 1 ≤ J := by omega
  have hx1 := quadratic_growth_one_le J hJ1 x hx0 hx
  have hsum := polynomial_source_scale_summable J d B hJ x (by linarith) hx a b c
    ((2 * C) ^ A) (2 * A) (2 * A) ha haB hb (by positivity)
  apply hsum.of_nonneg_of_le
  · intro n
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx1 n).1) A) (exp_pos _).le
  · intro n
    have hθ := pow_le_pow_left₀ (le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx1 n).1)
      (sourceTheta_bounds hJ1 hC hx1 n).2 A
    have hh := mul_le_mul_of_nonneg_right hθ (exp_pos
      (-b * (x n / ((J + n : ℕ) : ℝ) ^ a) + c * (x n / ((J - d + n : ℕ) : ℝ) ^ B))).le
    convert! hh using 1
    simp only [mul_pow, ← pow_mul]

/-- The parent-frequency error is summable with every horizon power. -/
theorem source_prior_error_summable
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (C : ℝ) (hC : 1 ≤ C) (A : ℕ) :
    Summable (fun n => sourcePriorError J x n * sourceTheta J C x n ^ A) := by
  have hJ1 : 1 ≤ J := by omega
  have hx1 := quadratic_growth_one_le J hJ1 x hx0 hx
  have hsum := theta_weighted_source_exponential_summable J 0 5 (by omega) x hx0 hx
    C 4 (1 / 4) 0 hC (by norm_num) (by norm_num) (by norm_num) A
  simp only [rpow_ofNat, zero_mul, add_zero] at hsum
  apply hsum.of_nonneg_of_le
  · intro n
    exact mul_nonneg (exp_pos _).le (pow_nonneg (le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx1 n).1) A)
  · intro n
    have hp : (0 : ℝ) < (J - 1 + n : ℕ) := by exact_mod_cast (show 0 < J - 1 + n by omega)
    have hpj : ((J - 1 + n : ℕ) : ℝ) ≤ ((J + n : ℕ) : ℝ) := by exact_mod_cast (show J - 1 + n ≤ J + n by omega)
    have hpow := pow_le_pow_left₀ hp.le hpj 4
    have hd := div_le_div_of_nonneg_left (le_trans zero_le_one (hx1 n))
      (by positivity : 0 < 4 * ((J - 1 + n : ℕ) : ℝ) ^ 4)
      (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4))
    have he : sourcePriorError J x n ≤ exp (-(1 / 4) * (x n / ((J + n : ℕ) : ℝ) ^ 4)) := by
      unfold sourcePriorError
      apply exp_le_exp.mpr
      convert! neg_le_neg hd using 1 <;> ring
    have hh := mul_le_mul_of_nonneg_right he
      (pow_nonneg (le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx1 n).1) A)
    simpa only [mul_comm] using hh

/-- The source shear/older-gradient product has an explicit decaying
exponential majorant at every normal stage after the two base exceptions. -/
theorem source_shear_gradient_bound
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (n : ℕ) :
    sourceEpsilon J x n * sourceOlderGradient J x n ^ 2 ≤
      8 * exp (-(1 / 2) * (x n / ((J + n : ℕ) : ℝ) ^ 7) +
        2 * (x n / ((J - 2 + n : ℕ) : ℝ) ^ 9)) := by
  have ho : (1 : ℝ) ≤ (J - 2 + n : ℕ) := by exact_mod_cast (show 1 ≤ J - 2 + n by omega)
  have hop : ((J - 2 + n : ℕ) : ℝ) ≤ ((J - 1 + n : ℕ) : ℝ) := by
    exact_mod_cast (show J - 2 + n ≤ J - 1 + n by omega)
  have hp : (0 : ℝ) < (J - 1 + n : ℕ) := lt_of_lt_of_le (by linarith : (0 : ℝ) < (J - 2 + n : ℕ)) hop
  have hpj : ((J - 1 + n : ℕ) : ℝ) ≤ ((J + n : ℕ) : ℝ) := by
    exact_mod_cast (show J - 1 + n ≤ J + n by omega)
  have hpow := pow_le_pow_left₀ hp.le hpj 7
  have hd := div_le_div_of_nonneg_left (hx n)
    (by positivity : 0 < 2 * ((J - 1 + n : ℕ) : ℝ) ^ 7)
    (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2))
  have he : sourceEpsilon J x n ≤ 2 * exp (-(1 / 2) * (x n / ((J + n : ℕ) : ℝ) ^ 7)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply exp_le_exp.mpr
    convert! neg_le_neg hd using 1 <;> ring
  have hden : ((J - 2 + n : ℕ) : ℝ) ^ 9 ≤
      ((J - 1 + n : ℕ) : ℝ) ^ 2 * ((J - 2 + n : ℕ) : ℝ) ^ 7 := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_trans zero_le_one ho) hop 2)
      (by positivity : 0 ≤ ((J - 2 + n : ℕ) : ℝ) ^ 7)
    simpa only [← pow_add] using hh
  have hdG := div_le_div_of_nonneg_left (hx n)
    (by positivity : 0 < ((J - 2 + n : ℕ) : ℝ) ^ 9) hden
  have hg : sourceOlderGradient J x n ≤ 2 * exp (x n / ((J - 2 + n : ℕ) : ℝ) ^ 9) := by
    have hle := exp_le_exp.mpr hdG
    have h1 : 1 ≤ exp (x n / ((J - 2 + n : ℕ) : ℝ) ^ 9) :=
      one_le_exp_iff.mpr (div_nonneg (hx n) (by positivity))
    unfold sourceOlderGradient
    linarith
  have hg₀ : 0 ≤ sourceOlderGradient J x n := by unfold sourceOlderGradient; positivity
  have hh := mul_le_mul he (pow_le_pow_left₀ hg₀ hg 2) (sq_nonneg _) (by positivity)
  convert! hh using 1
  rw [exp_add, show (2 : ℝ) * (x n / ((J - 2 + n : ℕ) : ℝ) ^ 9) =
    x n / ((J - 2 + n : ℕ) : ℝ) ^ 9 + x n / ((J - 2 + n : ℕ) : ℝ) ^ 9 by ring, exp_add]
  ring

/-- The change of the parent shear and older coefficients obeys every
polynomial smallness regime required by the ray analysis. -/
theorem source_shear_error_summable
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (C : ℝ) (hC : 1 ≤ C) (A : ℕ) :
    Summable (fun n => sourceEpsilon J x n * sourceTheta J C x n *
      sourceOlderGradient J x n ^ 2 * sourceTheta J C x n ^ A) := by
  have hJ1 : 1 ≤ J := by omega
  have hx1 := quadratic_growth_one_le J hJ1 x hx0 hx
  have hsum := (theta_weighted_source_exponential_summable J 2 9 (by omega) x hx0 hx
    C 7 (1 / 2) 2 hC (by norm_num) (by norm_num) (by norm_num) (A + 1)).mul_left 8
  simp only [rpow_ofNat] at hsum
  apply hsum.of_nonneg_of_le
  · intro n
    have hθ := le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx1 n).1
    unfold sourceEpsilon sourceOlderGradient
    positivity
  · intro n
    have hh := mul_le_mul_of_nonneg_right
      (source_shear_gradient_bound J hJ x (fun m => le_trans zero_le_one (hx1 m)) n)
      (pow_nonneg (le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx1 n).1) (A + 1))
    convert! hh using 1 <;> simp only [pow_succ] <;> ring

/-- The complete error specified by the logarithmic scales is summable
after multiplication by any fixed horizon power. -/
theorem source_coefficient_error_summable
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (C c : ℝ) (hC : 1 ≤ C) (hc : 0 ≤ c) (A : ℕ) :
    Summable (fun n => sourceCoefficientError J C c x n * sourceTheta J C x n ^ A) := by
  have hh := (((source_shear_error_summable J hJ x hx0 hx C hC A).add
    (source_prior_error_summable J hJ x hx0 hx C hC A)).add
    (source_neighbor_error_summable J hJ x hx0 hx C c hC hc A)).mul_left 16
  convert! hh using 1
  ext n
  unfold sourceCoefficientError
  ring

/-- In particular the actual source scales eventually satisfy the
quantitative `Θ^40` guard needed by the complete ODE frame analysis. -/
theorem source_coefficient_error_eventually_small
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (C c K : ℝ) (hC : 1 ≤ C) (hc : 0 ≤ c) :
    ∀ᶠ n in atTop, 1000000 * K * sourceCoefficientError J C c x n * sourceTheta J C x n ^ 40 ≤ 1 := by
  have hh := (source_coefficient_error_summable J hJ x hx0 hx C c hC hc 40).tendsto_atTop_zero.const_mul
    (1000000 * K)
  simp only [mul_zero] at hh
  have hh' := hh.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hh'] with n hn
  nlinarith only [hn]

end EulerPacketSourceScales

end

section

open Filter
open scoped Topology

namespace EulerPacketSourceTime

open Real EulerScale EulerPacketScaleGeometry EulerPacketSourceScales

/-- The preceding two shear logarithms are exactly those obtained by
substituting the quadratic recurrence into (37). -/
theorem preceding_scale_identities {p q x X Y : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hx : x = p ^ 2 * X) (hX : X = q ^ 2 * Y) :
    X / p ^ 5 = x / p ^ 7 ∧ Y / q ^ 5 = x / (p ^ 2 * q ^ 7) := by
  constructor
  · rw [hx]
    field_simp
  · rw [hx, hX]
    field_simp

/-- A frame normalization `a≤2` gives the explicit source epsilon bound. -/
theorem epsilon_of_shear_bound {a L : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ 2) :
    sqrt (a / exp L) ≤ 2 * exp (-L / 2) := by
  have hs : sqrt a ≤ 2 := (sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  rw [sqrt_div ha, ← exp_half]
  have hid : -L / 2 = -(L / 2) := by ring
  rw [hid, exp_neg]
  change sqrt a / exp (L / 2) ≤ 2 / exp (L / 2)
  exact div_le_div_of_nonneg_right hs (exp_pos (L / 2)).le

/-- The current time width in (37), after exact substitution of the scales. -/
noncomputable def sourceTimeWidth (J : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  3 * ((J + n : ℕ) : ℝ) ^ 2 * (x n) ^ 2 *
    exp (-x n / (2 * ((J - 1 + n : ℕ) : ℝ) ^ 7))

/-- The following time width, using `x_j=j²x_{j-1}` twice. -/
noncomputable def sourceNextTimeWidth (J : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  3 * (((J + n : ℕ) : ℝ) + 1) ^ 2 * ((J + n : ℕ) : ℝ) ^ 4 * (x n) ^ 2 *
    exp (-x n / (2 * ((J + n : ℕ) : ℝ) ^ 5))

/-- The exact quotient of consecutive time widths. -/
noncomputable def sourceTimeRatio (J : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (((J + n : ℕ) : ℝ) + 1) ^ 2 * ((J + n : ℕ) : ℝ) ^ 2 *
    exp (-x n / (2 * ((J + n : ℕ) : ℝ) ^ 5) +
      x n / (2 * ((J - 1 + n : ℕ) : ℝ) ^ 7))

/-- Exact cancellation computes the consecutive time-width quotient. -/
theorem source_time_ratio_identity (J : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    sourceNextTimeWidth J x n = sourceTimeRatio J x n * sourceTimeWidth J x n := by
  unfold sourceNextTimeWidth sourceTimeRatio sourceTimeWidth
  rw [exp_add]
  have hc : exp (x n / (2 * ((J - 1 + n : ℕ) : ℝ) ^ 7)) *
      exp (-x n / (2 * ((J - 1 + n : ℕ) : ℝ) ^ 7)) = 1 := by
    rw [← exp_add]
    convert! exp_zero using 1
    ring_nf
  linear_combination -(3 * (((J + n : ℕ) : ℝ) + 1) ^ 2 * ((J + n : ℕ) : ℝ) ^ 4 *
    (x n) ^ 2 * exp (-x n / (2 * ((J + n : ℕ) : ℝ) ^ 5))) * hc

/-- Consecutive time-width ratios are summable, so they tend to zero. -/
theorem source_time_ratio_summable
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    Summable (sourceTimeRatio J x) := by
  have hsum := polynomial_source_scale_summable J 1 7 (by omega) x (by linarith) hx
    5 (1 / 2) (1 / 2) 4 4 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [rpow_ofNat, pow_zero, mul_one] at hsum
  apply hsum.of_nonneg_of_le
  · intro n; unfold sourceTimeRatio; positivity
  · intro n
    have hj : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
    have hp : (((J + n : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((J + n : ℕ) : ℝ) ^ 2 := by
      nlinarith only [hj]
    have hh := mul_le_mul_of_nonneg_right hp (sq_nonneg ((J + n : ℕ) : ℝ))
    have hh' := mul_le_mul_of_nonneg_right hh (exp_pos
      (-x n / (2 * ((J + n : ℕ) : ℝ) ^ 5) + x n / (2 * ((J - 1 + n : ℕ) : ℝ) ^ 7))).le
    unfold sourceTimeRatio
    have hid : -x n / (2 * ((J + n : ℕ) : ℝ) ^ 5) + x n / (2 * ((J - 1 + n : ℕ) : ℝ) ^ 7) =
      -(1 / 2) * (x n / ((J + n : ℕ) : ℝ) ^ 5) + (1 / 2) * (x n / ((J - 1 + n : ℕ) : ℝ) ^ 7) := by ring
    rw [hid] at hh' ⊢
    convert! hh' using 1
    ring

/-- The actual next time width is eventually at most half of the current width. -/
theorem source_time_width_eventually_contracts
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    ∀ᶠ n in atTop, sourceNextTimeWidth J x n ≤ sourceTimeWidth J x n / 2 := by
  have hh := (source_time_ratio_summable J hJ x hx0 hx).tendsto_atTop_zero.eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hh] with n hn
  rw [source_time_ratio_identity]
  have hW : 0 ≤ sourceTimeWidth J x n := by unfold sourceTimeWidth; positivity
  have hb := mul_le_mul_of_nonneg_right hn hW
  nlinarith only [hb]

/-- The extra normalized horizon length has the explicit polynomial/exponential
bound asserted after (39). -/
theorem source_extra_time_bound
    (J : ℕ) (hJ : 1 ≤ J) (x : ℕ → ℝ) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ 2) :
    2 * sqrt (a * exp (x n / ((J - 1 + n : ℕ) : ℝ) ^ 7)) * sourceNextTimeWidth J x n ≤
      48 * ((J + n : ℕ) : ℝ) ^ 6 * (x n) ^ 2 *
        exp (-(1 / 2) * (x n / ((J + n : ℕ) : ℝ) ^ 5) +
          (1 / 2) * (x n / ((J - 1 + n : ℕ) : ℝ) ^ 7)) := by
  have hj : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
  have hs : sqrt a ≤ 2 := (sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  have hroot : sqrt (a * exp (x n / ((J - 1 + n : ℕ) : ℝ) ^ 7)) ≤
      2 * exp (x n / (2 * ((J - 1 + n : ℕ) : ℝ) ^ 7)) := by
    rw [sqrt_mul ha, ← exp_half]
    have hh := mul_le_mul_of_nonneg_right hs (exp_pos ((x n / ((J - 1 + n : ℕ) : ℝ) ^ 7) / 2)).le
    convert! hh using 1
    congr 2
    ring
  have hp : (((J + n : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((J + n : ℕ) : ℝ) ^ 2 := by nlinarith only [hj]
  have hW : 0 ≤ sourceNextTimeWidth J x n := by unfold sourceNextTimeWidth; positivity
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 2)) hW
  have hp' := mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ 12 * ((J + n : ℕ) : ℝ) ^ 4 * (x n) ^ 2 *
      exp (x n / (2 * ((J - 1 + n : ℕ) : ℝ) ^ 7)) * exp (-x n / (2 * ((J + n : ℕ) : ℝ) ^ 5)))
  unfold sourceNextTimeWidth at hh
  have hpE : x n / (2 * ((J - 1 + n : ℕ) : ℝ) ^ 7) =
      (1 / 2) * (x n / ((J - 1 + n : ℕ) : ℝ) ^ 7) := by ring
  have hnE : -x n / (2 * ((J + n : ℕ) : ℝ) ^ 5) =
      -(1 / 2) * (x n / ((J + n : ℕ) : ℝ) ^ 5) := by ring
  rw [hpE, hnE] at hh hp'
  rw [exp_add]
  change 2 * sqrt (a * exp (x n / ((J - 1 + n : ℕ) : ℝ) ^ 7)) *
    (3 * (((J + n : ℕ) : ℝ) + 1) ^ 2 * ((J + n : ℕ) : ℝ) ^ 4 * (x n) ^ 2 *
      exp (-x n / (2 * ((J + n : ℕ) : ℝ) ^ 5))) ≤ _
  rw [hnE]
  refine hh.trans ?_
  convert! hp' using 1 <;> ring

/-- Every horizon power times the extra normalized length is summable. -/
theorem source_extra_time_summable
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (C : ℝ) (hC : 1 ≤ C) (A : ℕ) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (ha₂ : ∀ n, a n ≤ 2) :
    Summable (fun n => 2 * sqrt (a n * exp (x n / ((J - 1 + n : ℕ) : ℝ) ^ 7)) *
      sourceNextTimeWidth J x n * sourceTheta J C x n ^ A) := by
  have hJ1 : 1 ≤ J := by omega
  have hx1 := quadratic_growth_one_le J hJ1 x hx0 hx
  have hsum := polynomial_source_scale_summable J 1 7 (by omega) x (by linarith) hx
    5 (1 / 2) (1 / 2) (48 * (2 * C) ^ A) (6 + 2 * A) (2 + 2 * A)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  simp only [rpow_ofNat] at hsum
  apply hsum.of_nonneg_of_le
  · intro n
    have hθ := le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx1 n).1
    unfold sourceNextTimeWidth
    positivity
  · intro n
    have hθ₀ := le_trans zero_le_one (sourceTheta_bounds hJ1 hC hx1 n).1
    have hθ := pow_le_pow_left₀ hθ₀ (sourceTheta_bounds hJ1 hC hx1 n).2 A
    have hh := mul_le_mul (source_extra_time_bound J hJ1 x n (ha n) (ha₂ n)) hθ
      (pow_nonneg hθ₀ A) (by positivity)
    convert! hh using 1
    simp only [mul_pow, pow_add, ← pow_mul]
    ring

/-- The parent-shear square is negligible relative to the newly chosen shear. -/
theorem source_parent_shear_square_ratio_summable
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    Summable (fun n => exp (2 * x n / ((J - 1 + n : ℕ) : ℝ) ^ 7) /
      exp (x n / ((J + n : ℕ) : ℝ) ^ 5)) := by
  have hh := source_scale_exponential_summable J 1 7 (by omega) x (by linarith) hx
    5 1 2 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  simp only [rpow_ofNat, neg_one_mul, zero_mul, add_zero] at hh
  apply hh.congr
  intro n
  rw [← exp_sub]
  congr 1
  ring

/-- The good-interval pressure costs of the source are summable. -/
theorem source_good_interval_cost_summable
    (J : ℕ) (hJ : 3 ≤ J) (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    Summable (fun n => exp (-x n / ((J + n : ℕ) : ℝ) ^ 3) *
      exp (x n / ((J + n : ℕ) : ℝ) ^ 5) *
      exp (x n / ((J - 1 + n : ℕ) : ℝ) ^ 7)) := by
  have hsum := source_scale_exponential_summable J 1 5 (by omega) x (by linarith) hx
    3 1 2 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  simp only [rpow_ofNat, neg_one_mul, zero_mul, add_zero] at hsum
  have hx1 := quadratic_growth_one_le J (by omega) x hx0 hx
  apply hsum.of_nonneg_of_le
  · intro n; positivity
  · intro n
    have hp : (1 : ℝ) ≤ (J - 1 + n : ℕ) := by exact_mod_cast (show 1 ≤ J - 1 + n by omega)
    have hpj : ((J - 1 + n : ℕ) : ℝ) ≤ ((J + n : ℕ) : ℝ) := by exact_mod_cast (show J - 1 + n ≤ J + n by omega)
    have hd₁ := div_le_div_of_nonneg_left (le_trans zero_le_one (hx1 n))
      (by positivity : 0 < ((J - 1 + n : ℕ) : ℝ) ^ 5) (pow_le_pow_left₀ (by linarith) hpj 5)
    have hd₂ := div_le_div_of_nonneg_left (le_trans zero_le_one (hx1 n))
      (by positivity : 0 < ((J - 1 + n : ℕ) : ℝ) ^ 5) (pow_le_pow_right₀ hp (by decide : 5 ≤ 7))
    rw [← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    simp only [div_eq_mul_inv] at hd₁ hd₂ ⊢
    nlinarith only [hd₁, hd₂]

end EulerPacketSourceTime

end

section

open Filter
open scoped Topology

namespace EulerPacketBaseScales

open Real

/-- A negative total real power absorbs a fixed monomial horizon. -/
theorem base_power_decay (T p : ℝ) (m k : ℕ)
    (hp : p + 2 * m + k < 0) :
    Tendsto (fun x : ℝ => x ^ p * (T * x ^ 2) ^ m * x ^ k) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).const_mul (T ^ m)
  simp only [neg_neg, mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [rpow_add hx, rpow_add hx]
  have hm : (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; rfl
  rw [hm, rpow_natCast, rpow_natCast]
  simp only [mul_pow, pow_mul]
  ring

/-- Exponential decay absorbs every fixed real polynomial power and
every fixed monomial horizon power. -/
theorem base_exponential_decay (T p b : ℝ) (m k : ℕ) (hb : 0 < b) :
    Tendsto (fun x : ℝ => x ^ p * exp (-b * x) * (T * x ^ 2) ^ m * x ^ k)
      atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 2 * m + k) b hb).const_mul (T ^ m)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [rpow_add hx, rpow_add hx]
  have hm : (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; rfl
  rw [hm, rpow_natCast, rpow_natCast]
  simp only [mul_pow, pow_mul]
  ring

/-- The first normal stage has `h=x₀^1000`, hence epsilon of order
`x₀^-500`; its complete coefficient error beats `x₀^-10 Θ^-60`. -/
theorem first_stage_coefficient_error_tendsto_zero
    (T D N b : ℝ) (hD : 1000 ≤ D) (hb : 0 < b) :
    Tendsto (fun x : ℝ =>
      (16 * (8 * x ^ (-500 : ℝ) * (T * x ^ 2) +
        x ^ (-D / 4) + x ^ N * exp (-b * x))) * (T * x ^ 2) ^ 60 * x ^ 10)
      atTop (𝓝 0) := by
  have h₁ := (base_power_decay T (-500) 61 10 (by norm_num)).const_mul 8
  have h₂ := base_power_decay T (-D / 4) 60 10 (by push_cast; linarith)
  have h₃ := base_exponential_decay T N b 60 10 hb
  have hh := ((h₁.add h₂).add h₃).const_mul 16
  simp only [mul_zero, add_zero] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [show (61 : ℕ) = 60 + 1 from rfl, pow_succ]
  ring

/-- At the special second stage the older gradient is polynomial in
the base scale, while the new inverse shear is exponentially small. -/
theorem second_stage_shear_error_tendsto_zero
    (T b : ℝ) (hb : 0 < b) (A : ℕ) :
    Tendsto (fun x : ℝ => exp (-b * x) * (1 + x ^ (1000 : ℕ)) ^ 2 *
      (T * x ^ 2) ^ A) atTop (𝓝 0) := by
  have h₀ := base_exponential_decay T 0 b A 0 hb
  have h₁ := (base_exponential_decay T 1000 b A 0 hb).const_mul 2
  have h₂ := base_exponential_decay T 2000 b A 0 hb
  have hh := (h₀.add h₁).add h₂
  simp only [mul_zero, add_zero] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro x
  dsimp only
  simp only [rpow_zero, rpow_ofNat, pow_zero, mul_one, one_mul]
  have hp : x ^ (2000 : ℕ) = (x ^ (1000 : ℕ)) ^ 2 := by rw [← pow_mul]
  rw [hp]
  ring

/-- The exact base horizon `6 J² x₀^(2-1000/2)` tends to zero. -/
theorem base_horizon_tendsto_zero (J : ℝ) :
    Tendsto (fun x : ℝ => 6 * J ^ 2 * x ^ (2 - 1000 / 2 : ℝ)) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 498)).const_mul (6 * J ^ 2)
  norm_num at hh ⊢
  exact hh

/-- The core-volume guard `h r³ Sbase`, with `r=x₀^-1000`,
also tends to zero from the explicit base choices. -/
theorem base_core_volume_cost_tendsto_zero (J : ℝ) :
    Tendsto (fun x : ℝ => x ^ (1000 : ℕ) * (x ^ (-1000 : ℝ)) ^ 3 *
      (6 * J ^ 2 * x ^ (-498 : ℝ))) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2498)).const_mul (6 * J ^ 2)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hid : (-2498 : ℝ) = 1000 + (-1000) * 3 + (-498) := by norm_num
  rw [hid, rpow_add hx, rpow_add hx, rpow_mul hx.le]
  norm_num only [rpow_ofNat]
  ring

end EulerPacketBaseScales

end

section

open Filter
open scoped Topology

namespace EulerPacketUniformScaleSums

open Real EulerScale

/-- Once the initial stage dominates the fixed polynomial exponent,
the rescaled quadratic sequence grows by at least a factor two at every step. -/
theorem polynomial_scale_doubles
    (J A : ℕ) (hJ : 1 ≤ J) (hJA : (2 : ℝ) ^ (A + 1) ≤ (J : ℝ) ^ 2)
    (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) (n : ℕ) :
    2 * (x n / ((J + n : ℕ) : ℝ) ^ A) ≤ x (n + 1) / ((J + (n + 1) : ℕ) : ℝ) ^ A := by
  have hxp := quadratic_growth_pos J hJ x hx0 hx
  have hj1 : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
  have hj : (0 : ℝ) < (J + n : ℕ) := by linarith
  have hJj : (J : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show J ≤ J + n by omega)
  have hJ₀ : (0 : ℝ) ≤ J := by positivity
  have hpower : (2 : ℝ) ^ (A + 1) ≤ ((J + n : ℕ) : ℝ) ^ 2 :=
    hJA.trans (pow_le_pow_left₀ hJ₀ hJj 2)
  have hn : ((J + (n + 1) : ℕ) : ℝ) = ((J + n : ℕ) : ℝ) + 1 := by push_cast; ring
  have hden : (((J + n : ℕ) : ℝ) + 1) ^ A ≤ (2 : ℝ) ^ A * ((J + n : ℕ) : ℝ) ^ A := by
    have hh := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (J + n : ℕ) + 1)
      (by linarith : ((J + n : ℕ) : ℝ) + 1 ≤ 2 * ((J + n : ℕ) : ℝ)) A
    simpa only [mul_pow] using hh
  rw [hx, hn]
  calc
    2 * (x n / ((J + n : ℕ) : ℝ) ^ A) ≤
        (((J + n : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ A) * (x n / ((J + n : ℕ) : ℝ) ^ A) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (hxp n).le (pow_nonneg hj.le A))
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ A)).2
      simpa only [pow_succ, mul_comm] using hpower
    _ = (((J + n : ℕ) : ℝ) ^ 2 * x n) / ((2 : ℝ) ^ A * ((J + n : ℕ) : ℝ) ^ A) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (hxp n).le)
      (by positivity : 0 < (((J + n : ℕ) : ℝ) + 1) ^ A) hden

/-- The entire positive exponent sequence is bounded below by its first
term times `2^n`, uniformly in the initial scale. -/
theorem polynomial_scale_geometric_lower
    (J A : ℕ) (hJ : 1 ≤ J) (hJA : (2 : ℝ) ^ (A + 1) ≤ (J : ℝ) ^ 2)
    (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) :
    ∀ n, (2 : ℝ) ^ n * (x 0 / (J : ℝ) ^ A) ≤ x n / ((J + n : ℕ) : ℝ) ^ A := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hh := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2)
      have hd := polynomial_scale_doubles J A hJ hJA x hx0 hx n
      rw [pow_succ]
      nlinarith only [hh, hd]

/-- A simple exact comparison between binary growth and the stage count. -/
theorem stage_count_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      push_cast
      rw [pow_succ]
      have hn : (0 : ℝ) ≤ n := by positivity
      nlinarith only [ih, hn]

/-- Every term of the source exponential series is bounded by one
explicit geometric series whose ratio depends only on the first scale. -/
theorem source_exponential_geometric_majorant
    (J A : ℕ) (hJ : 1 ≤ J) (hJA : (2 : ℝ) ^ (A + 1) ≤ (J : ℝ) ^ 2)
    (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (b : ℝ) (hb : 0 < b) (n : ℕ) :
    exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A)) ≤
      exp (-b * (x 0 / (J : ℝ) ^ A)) * exp (-b * (x 0 / (J : ℝ) ^ A)) ^ n := by
  have hJp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hd := polynomial_scale_geometric_lower J A hJ hJA x hx0 hx n
  have hn := mul_le_mul_of_nonneg_right (stage_count_le_two_pow n)
    (div_nonneg hx0.le (pow_nonneg hJp.le A))
  have he : -b * (x n / ((J + n : ℕ) : ℝ) ^ A) ≤
      -b * (x 0 / (J : ℝ) ^ A) + (n : ℝ) * (-b * (x 0 / (J : ℝ) ^ A)) := by
    have hh := mul_le_mul_of_nonpos_left (hn.trans hd) (neg_nonpos.mpr hb.le)
    nlinarith only [hh]
  have hh := exp_le_exp.mpr he
  simpa only [exp_add, exp_nat_mul] using hh

/-- The full exponential-cost sum has an explicit upper bound tending
to zero as the initial scale increases. This makes the uniform small-sum
choice in the source quantitative. -/
theorem source_exponential_tsum_bound
    (J A : ℕ) (hJ : 1 ≤ J) (hJA : (2 : ℝ) ^ (A + 1) ≤ (J : ℝ) ^ 2)
    (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (b : ℝ) (hb : 0 < b) :
    (∑' n, exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ A))) ≤
      exp (-b * (x 0 / (J : ℝ) ^ A)) / (1 - exp (-b * (x 0 / (J : ℝ) ^ A))) := by
  have hJp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  let r := exp (-b * (x 0 / (J : ℝ) ^ A))
  have hr₀ : 0 ≤ r := (exp_pos _).le
  have hr : |r| < 1 := by
    rw [abs_of_nonneg hr₀]
    apply exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hb) (div_pos hx0 (pow_pos hJp A))
  have hgeom := (summable_geometric_of_abs_lt_one hr).mul_left r
  have hsum := exponential_decay_summable J hJ x hx0 hx A b hb
  have hh := hsum.tsum_le_tsum (source_exponential_geometric_majorant J A hJ hJA x hx0 hx b hb) hgeom
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hr] at hh
  simpa only [r, div_eq_mul_inv] using hh

/-- The explicit geometric-series bound vanishes as `x₀` tends to infinity. -/
theorem source_exponential_bound_tendsto_zero (J A : ℕ) (hJ : 1 ≤ J)
    (b : ℝ) (hb : 0 < b) :
    Tendsto (fun X : ℝ => exp (-b * (X / (J : ℝ) ^ A)) /
      (1 - exp (-b * (X / (J : ℝ) ^ A)))) atTop (𝓝 0) := by
  have hJp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hh := EulerPacketBaseScales.base_exponential_decay 1 0 (b / (J : ℝ) ^ A) 0 0
    (div_pos hb (pow_pos hJp A))
  simp only [rpow_zero, one_mul, pow_zero, mul_one] at hh
  have hh' : Tendsto (fun X : ℝ => exp (-b * (X / (J : ℝ) ^ A))) atTop (𝓝 0) := by
    convert! hh using 1
    ext X
    congr 1
    ring
  have hd := hh'.div (tendsto_const_nhds.sub hh') (by norm_num : (1 : ℝ) - 0 ≠ 0)
  simp only [sub_zero, zero_div] at hd
  convert! hd using 1

end EulerPacketUniformScaleSums

end

section

open Filter
open scoped Topology

namespace EulerPacketUniformLogBounds

open Real EulerScale EulerPacketUniformScaleSums

/-- Every fixed polynomial logarithm is bounded by a simple product of
the stage and the square root of the scale. -/
theorem polynomial_log_bound {j X C p q : ℝ} (hj : 1 ≤ j) (hX : 1 ≤ X) :
    C + p * log j + q * log X ≤ (|C| + |p| + 2 * |q|) * j * sqrt X := by
  have hjp : 0 < j := by linarith
  have hXp : 0 < X := by linarith
  have hs : 1 ≤ sqrt X := one_le_sqrt.mpr hX
  have hsj : 1 ≤ j * sqrt X := one_le_mul_of_one_le_of_one_le hj hs
  have hlj : 0 ≤ log j := log_nonneg hj
  have hlX : 0 ≤ log X := log_nonneg hX
  have hljb : log j ≤ j := (log_le_sub_one_of_pos hjp).trans (by linarith)
  have hlXb : log X ≤ 2 * sqrt X := by
    have hh := log_le_sub_one_of_pos (sqrt_pos.mpr hXp)
    rw [log_sqrt hXp.le] at hh
    linarith
  have hCb : C ≤ |C| * j * sqrt X := by
    have hh := mul_le_mul_of_nonneg_left hsj (abs_nonneg C)
    nlinarith only [hh, le_abs_self C]
  have hp₁ := mul_le_mul_of_nonneg_right (le_abs_self p) hlj
  have hp₂ := mul_le_mul_of_nonneg_left hljb (abs_nonneg p)
  have hp₃ := mul_le_mul_of_nonneg_left hs (mul_nonneg (abs_nonneg p) hjp.le)
  have hq₁ := mul_le_mul_of_nonneg_right (le_abs_self q) hlX
  have hq₂ := mul_le_mul_of_nonneg_left hlXb (abs_nonneg q)
  have hq₃ := mul_le_mul_of_nonneg_right hj (mul_nonneg (by positivity : 0 ≤ 2 * |q|) (sqrt_nonneg X))
  nlinarith only [hCb, hp₁, hp₂, hp₃, hq₁, hq₂, hq₃]

/-- A single explicit lower bound on the initial scale absorbs the
polynomial logarithms at every subsequent quadratic stage. -/
theorem polynomial_logs_uniformly_absorbed
    (J A : ℕ) (hJ : 1 ≤ J)
    (hJA : (2 : ℝ) ^ (2 * A + 3) ≤ (J : ℝ) ^ 2)
    (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (C p q b : ℝ) (hb : 0 < b)
    (hlarge : (2 * (|C| + |p| + 2 * |q|) / b) ^ 2 * (J : ℝ) ^ (2 * A + 2) ≤ x 0) :
    ∀ n, C + p * log ((J + n : ℕ) : ℝ) + q * log (x n) ≤
      (b / 2) * (x n / ((J + n : ℕ) : ℝ) ^ A) := by
  let S := |C| + |p| + 2 * |q|
  let L := 2 * S / b
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hx1 := quadratic_growth_one_le J hJ x hx0 hx
  have hgeom := polynomial_scale_geometric_lower J (2 * A + 2) hJ
    (by simpa only [show 2 * A + 2 + 1 = 2 * A + 3 by omega] using hJA) x (by linarith) hx
  intro n
  have hj1 : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
  have hj : (0 : ℝ) < (J + n : ℕ) := by linarith
  have hstart : L ^ 2 ≤ x 0 / (J : ℝ) ^ (2 * A + 2) := by
    apply (le_div_iff₀ (pow_pos hJp _)).2
    exact hlarge
  have hone : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hbase := mul_le_mul_of_nonneg_right hone
    (div_nonneg (le_trans zero_le_one hx0) (pow_nonneg hJp.le (2 * A + 2)))
  have hscale : L ^ 2 ≤ x n / ((J + n : ℕ) : ℝ) ^ (2 * A + 2) := by
    nlinarith only [hstart, hbase, hgeom n]
  have hsquare := (le_div_iff₀ (pow_pos hj (2 * A + 2))).mp hscale
  have hroot : L * ((J + n : ℕ) : ℝ) ^ (A + 1) ≤ sqrt (x n) := by
    have hp : (((J + n : ℕ) : ℝ) ^ (A + 1)) ^ 2 = ((J + n : ℕ) : ℝ) ^ (2 * A + 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hs := sq_sqrt (le_trans zero_le_one (hx1 n))
    have hn : 0 ≤ L * ((J + n : ℕ) : ℝ) ^ (A + 1) := by positivity
    nlinarith only [hsquare, hp, hs, hn, sqrt_nonneg (x n)]
  have hlog := polynomial_log_bound (C := C) (p := p) (q := q) hj1 (hx1 n)
  have hlogmul := mul_le_mul_of_nonneg_right hlog (pow_nonneg hj.le A)
  have hrootmul := mul_le_mul_of_nonneg_right hroot
    (mul_nonneg (div_nonneg hb.le (by norm_num : (0 : ℝ) ≤ 2)) (sqrt_nonneg (x n)))
  have hLS : (b / 2) * L = S := by dsimp [L]; field_simp
  have hid : (b / 2) * (x n / ((J + n : ℕ) : ℝ) ^ A) =
      ((b / 2) * x n) / ((J + n : ℕ) : ℝ) ^ A := by ring
  rw [hid]
  apply (le_div_iff₀ (pow_pos hj A)).2
  have hmul : S * ((J + n : ℕ) : ℝ) ^ (A + 1) * sqrt (x n) ≤ (b / 2) * x n := by
    calc
      _ = (L * ((J + n : ℕ) : ℝ) ^ (A + 1)) * ((b / 2) * sqrt (x n)) := by rw [← hLS]; ring
      _ ≤ sqrt (x n) * ((b / 2) * sqrt (x n)) := hrootmul
      _ = (b / 2) * (sqrt (x n)) ^ 2 := by ring
      _ = _ := by rw [sq_sqrt (le_trans zero_le_one (hx1 n))]
  rw [pow_succ] at hmul
  dsimp only [S] at hmul
  nlinarith only [hlogmul, hmul]

end EulerPacketUniformLogBounds

end

section

open Filter
open scoped Topology

namespace EulerPacketUniformScaleChoice

open Real EulerScale EulerPacketScaleGeometry EulerPacketUniformScaleSums EulerPacketUniformLogBounds

/-- One sufficiently large initial stage makes every predecessor-log
coefficient small, uniformly over all subsequent stages. -/
theorem exists_uniform_stage_choice (d B N : ℕ) (a c b : ℝ)
    (haB : a < B) (hb : 0 < b) :
    ∃ J : ℕ, 3 ≤ J ∧ d < J ∧ (2 : ℝ) ^ (2 * N + 3) ≤ (J : ℝ) ^ 2 ∧
      ∀ n, c * (((J + n : ℕ) : ℝ) ^ a / ((J - d + n : ℕ) : ℝ) ^ B) ≤ b / 4 := by
  have hh := (stage_rpow_div_shifted_power_tendsto_zero (d + 1) d B (by omega) a haB).const_mul c
  simp only [mul_zero] at hh
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hh.eventually_le_const (by positivity : (0 : ℝ) < b / 4))
  let R : ℕ := 2 ^ (2 * N + 3) + 3
  let J : ℕ := (d + 1) + M + R
  have hR3 : 3 ≤ R := Nat.le_add_left 3 _
  have hJ3 : 3 ≤ J := by dsimp [J]; omega
  have hdJ : d < J := by dsimp [J]; omega
  have hpJ : (2 : ℝ) ^ (2 * N + 3) ≤ (J : ℝ) := by
    exact_mod_cast (show 2 ^ (2 * N + 3) ≤ J by dsimp [J, R]; omega)
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  refine ⟨J, hJ3, hdJ, by nlinarith only [hpJ, hJr], ?_⟩
  intro n
  have h := hM (M + R + n) (by omega)
  have hj : d + 1 + (M + R + n) = J + n := by dsimp [J]; omega
  have hp : d + 1 - d + (M + R + n) = J - d + n := by dsimp [J]; omega
  simpa only [hj, hp] using h

/-- For a stage chosen above, one explicit lower bound on the initial
scale controls all logarithmic scale errors at once. -/
theorem uniform_source_exponent_bound
    (J d B N : ℕ) (hJ : 1 ≤ J) (hdJ : d < J)
    (hJN : (2 : ℝ) ^ (2 * N + 3) ≤ (J : ℝ) ^ 2)
    (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (a b c C p q : ℝ) (haN : a ≤ N) (hb : 0 < b)
    (hcoeff : ∀ n, c * (((J + n : ℕ) : ℝ) ^ a / ((J - d + n : ℕ) : ℝ) ^ B) ≤ b / 4)
    (hlarge : (4 * (|C| + |p| + 2 * |q|) / b) ^ 2 * (J : ℝ) ^ (2 * N + 2) ≤ x 0) :
    ∀ n, -b * (x n / ((J + n : ℕ) : ℝ) ^ a) +
      c * (x n / ((J - d + n : ℕ) : ℝ) ^ B) +
      C + p * log ((J + n : ℕ) : ℝ) + q * log (x n) ≤
      -(b / 2) * (x n / ((J + n : ℕ) : ℝ) ^ N) := by
  have hx1 := quadratic_growth_one_le J hJ x hx0 hx
  have hlog := polynomial_logs_uniformly_absorbed J N hJ hJN x hx0 hx C p q (b / 2)
    (by positivity) (by convert! hlarge using 1; ring)
  intro n
  have hj1 : (1 : ℝ) ≤ (J + n : ℕ) := by exact_mod_cast (show 1 ≤ J + n by omega)
  have hj : (0 : ℝ) < (J + n : ℕ) := by linarith
  have hp : (0 : ℝ) < (J - d + n : ℕ) := by exact_mod_cast (show 0 < J - d + n by omega)
  have hxn : 0 < x n := by linarith [hx1 n]
  have hpow : ((J + n : ℕ) : ℝ) ^ a ≤ ((J + n : ℕ) : ℝ) ^ N := by
    simpa only [rpow_natCast] using rpow_le_rpow_of_exponent_le hj1 haN
  have hscales := div_le_div_of_nonneg_left hxn.le (rpow_pos_of_pos hj a) hpow
  have hcm := mul_le_mul_of_nonneg_right (hcoeff n)
    (div_nonneg hxn.le (rpow_nonneg hj.le a))
  have hct : c * (x n / ((J - d + n : ℕ) : ℝ) ^ B) ≤
      (b / 4) * (x n / ((J + n : ℕ) : ℝ) ^ a) := by
    convert! hcm using 1
    field_simp [(rpow_pos_of_pos hj a).ne', hp.ne']
  have hscaleB := mul_le_mul_of_nonneg_left hscales hb.le
  have hl := hlog n
  nlinarith only [hct, hscaleB, hl]

/-- The complete logarithmic source cost has a uniform geometric-series
bound after choosing the stage and then the initial scale. -/
theorem uniform_source_cost_tsum_bound
    (J d B N : ℕ) (hJ : 1 ≤ J) (hdJ : d < J)
    (hJN : (2 : ℝ) ^ (2 * N + 3) ≤ (J : ℝ) ^ 2)
    (x : ℕ → ℝ) (hx0 : 1 ≤ x 0)
    (hx : ∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n)
    (a b c C p q : ℝ) (haN : a ≤ N) (hb : 0 < b)
    (hcoeff : ∀ n, c * (((J + n : ℕ) : ℝ) ^ a / ((J - d + n : ℕ) : ℝ) ^ B) ≤ b / 4)
    (hlarge : (4 * (|C| + |p| + 2 * |q|) / b) ^ 2 * (J : ℝ) ^ (2 * N + 2) ≤ x 0) :
    (∑' n, exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ a) +
      c * (x n / ((J - d + n : ℕ) : ℝ) ^ B) +
      C + p * log ((J + n : ℕ) : ℝ) + q * log (x n))) ≤
      exp (-(b / 2) * (x 0 / (J : ℝ) ^ N)) /
        (1 - exp (-(b / 2) * (x 0 / (J : ℝ) ^ N))) := by
  have hmajor := fun n => exp_le_exp.mpr
    (uniform_source_exponent_bound J d B N hJ hdJ hJN x hx0 hx a b c C p q haN hb hcoeff hlarge n)
  have hsum := exponential_decay_summable J hJ x (by linarith) hx N (b / 2) (by positivity)
  have hcost := hsum.of_nonneg_of_le (fun _ => (exp_pos _).le) hmajor
  have hh := hcost.tsum_le_tsum hmajor hsum
  have hpower : (2 : ℝ) ^ (N + 1) ≤ (J : ℝ) ^ 2 := by
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : N + 1 ≤ 2 * N + 3)).trans hJN
  exact hh.trans (source_exponential_tsum_bound J N hJ hpower x (by linarith) hx (b / 2) (by positivity))

/-- The source's order of parameter choice is valid: first one chooses
the stage `J`, then the base scale `x₀`, and the whole infinite sum is
arbitrarily small. This includes the real support exponent `7/2`. -/
theorem source_uniform_small_sum_choice
    (d B N : ℕ) (a b c C p q : ℝ) (haB : a < B) (haN : a ≤ N) (hb : 0 < b) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℝ, 1 ≤ X₀ ∧
      ∀ x : ℕ → ℝ, X₀ ≤ x 0 →
        (∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) →
        (∑' n, exp (-b * (x n / ((J + n : ℕ) : ℝ) ^ a) +
          c * (x n / ((J - d + n : ℕ) : ℝ) ^ B) +
          C + p * log ((J + n : ℕ) : ℝ) + q * log (x n))) ≤ δ := by
  obtain ⟨J, hJ3, hdJ, hJN, hcoeff⟩ := exists_uniform_stage_choice d B N a c b haB hb
  have hJ : 1 ≤ J := by omega
  refine ⟨J, hJ3, ?_⟩
  intro δ hδ
  have hh := source_exponential_bound_tendsto_zero J N hJ (b / 2) (by positivity)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hh.eventually_le_const hδ)
  let L := (4 * (|C| + |p| + 2 * |q|) / b) ^ 2 * (J : ℝ) ^ (2 * N + 2)
  let X₀ := max 1 (max L Y)
  have hX₀ : 1 ≤ X₀ := le_max_left _ _
  refine ⟨X₀, hX₀, ?_⟩
  intro x hx0 hx
  have hx1 : 1 ≤ x 0 := hX₀.trans hx0
  have hlarge : L ≤ x 0 := (le_trans (le_max_left L Y) (le_max_right 1 (max L Y))).trans hx0
  have hYx : Y ≤ x 0 := (le_trans (le_max_right L Y) (le_max_right 1 (max L Y))).trans hx0
  exact (uniform_source_cost_tsum_bound J d B N hJ hdJ hJN x hx1 hx a b c C p q
    haN hb hcoeff hlarge).trans (hY (x 0) hYx)

end EulerPacketUniformScaleChoice

end

section

open Filter
open scoped Topology

namespace EulerPacketFiniteScaleChoice

open Real EulerPacketUniformScaleChoice EulerPacketUniformScaleSums

/-- Every finite collection of scale inequalities allows the same
choices of `J` and then `x₀`. Thus the source's different coefficient,
neighbor, time, and pressure-cost requirements can be imposed together. -/
theorem finite_source_uniform_small_sum_choice
    {ι : Type*} [Fintype ι] (d B N : ι → ℕ) (a b c C p q : ι → ℝ)
    (haB : ∀ i, a i < B i) (haN : ∀ i, a i ≤ N i) (hb : ∀ i, 0 < b i) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℝ, 1 ≤ X₀ ∧
      ∀ x : ℕ → ℝ, X₀ ≤ x 0 →
        (∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) → ∀ i,
        (∑' n, exp (-(b i) * (x n / ((J + n : ℕ) : ℝ) ^ (a i)) +
          c i * (x n / ((J - d i + n : ℕ) : ℝ) ^ (B i)) +
          C i + p i * log ((J + n : ℕ) : ℝ) + q i * log (x n))) ≤ δ := by
  classical
  choose Ji hJi3 hJid hJiN hJiC using fun i =>
    exists_uniform_stage_choice (d i) (B i) (N i) (a i) (c i) (b i) (haB i) (hb i)
  let J := max 3 (Finset.univ.sup Ji)
  have hJ3 : 3 ≤ J := le_max_left _ _
  have hJ1 : 1 ≤ J := by omega
  have hJiLe (i : ι) : Ji i ≤ J :=
    (Finset.le_sup (f := Ji) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hdJ (i : ι) : d i < J := lt_of_lt_of_le (hJid i) (hJiLe i)
  have hJN (i : ι) : (2 : ℝ) ^ (2 * N i + 3) ≤ (J : ℝ) ^ 2 := by
    exact (hJiN i).trans (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hJiLe i) 2)
  have hcoeff (i : ι) (n : ℕ) :
      c i * (((J + n : ℕ) : ℝ) ^ (a i) / ((J - d i + n : ℕ) : ℝ) ^ (B i)) ≤ b i / 4 := by
    have hh := hJiC i (J - Ji i + n)
    have hj : Ji i + (J - Ji i + n) = J + n := by have hi := hJiLe i; omega
    have hp : Ji i - d i + (J - Ji i + n) = J - d i + n := by
      have hi := hJiLe i
      have hid := hJid i
      omega
    simpa only [hj, hp] using hh
  refine ⟨J, hJ3, ?_⟩
  intro δ hδ
  have hboth : ∀ᶠ X : ℝ in atTop, ∀ i : ι,
      (4 * (|C i| + |p i| + 2 * |q i|) / b i) ^ 2 * (J : ℝ) ^ (2 * N i + 2) ≤ X ∧
      exp (-(b i / 2) * (X / (J : ℝ) ^ N i)) /
        (1 - exp (-(b i / 2) * (X / (J : ℝ) ^ N i))) ≤ δ := by
    apply eventually_all.2
    intro i
    have hi := source_exponential_bound_tendsto_zero J (N i) hJ1 (b i / 2)
      (div_pos (hb i) (by norm_num))
    exact (eventually_ge_atTop _).and (hi.eventually_le_const hδ)
  obtain ⟨X, hX⟩ := eventually_atTop.1 hboth
  refine ⟨max 1 X, le_max_left _ _, ?_⟩
  intro x hx0 hx i
  have hx1 : 1 ≤ x 0 := (le_max_left 1 X).trans hx0
  have hall := hX (x 0) ((le_max_right 1 X).trans hx0) i
  exact (uniform_source_cost_tsum_bound J (d i) (B i) (N i) hJ1 (hdJ i) (hJN i)
    x hx1 hx (a i) (b i) (c i) (C i) (p i) (q i) (haN i) (hb i) (hcoeff i) hall.1).trans hall.2

end EulerPacketFiniteScaleChoice

end

section

namespace EulerPacketScaleActivation

open Real EulerPacketScaleGeometry

/-- The actual quadratic target and frame invariant imply every basic
small-beta and target-time guard used in the scalar ODE estimates. -/
theorem source_activation_ode_guards {j x β : ℝ}
    (hj : 3 ≤ j) (hx : 8 ≤ x)
    (hβx : 1 / 2 ≤ β * x ^ 2) (hβx₂ : β * x ^ 2 ≤ 2) :
    0 < β ∧ β ≤ 1 / 16 ∧ 0 < sqrt β ∧ sqrt β ≤ 1 / 4 ∧
    1 / sqrt β ≤ (j ^ 2 * x) / sqrt β ∧
    (j ^ 2 * x) / sqrt β ≤ 2 * j ^ 2 * x ^ 2 ∧
    0 < 1 / (j ^ 2 * x) ∧ 1 / (j ^ 2 * x) ≤ 1 / 2 := by
  have hxp : 0 < x := by linarith
  have hjp : 0 < j := by linarith
  have hβ : 0 < β := by nlinarith only [hβx, sq_nonneg x]
  have hx64 : 64 ≤ x ^ 2 := by nlinarith only [hx]
  have hm := mul_le_mul_of_nonneg_left hx64 hβ.le
  have hβsmall : β ≤ 1 / 16 := by nlinarith only [hm, hβx₂]
  have hσ : 0 < sqrt β := sqrt_pos.mpr hβ
  have hσsmall : sqrt β ≤ 1 / 4 := (sqrt_le_iff).2 ⟨by norm_num, by nlinarith only [hβsmall]⟩
  have hj2 : 9 ≤ j ^ 2 := by nlinarith only [hj]
  have hX : 2 ≤ j ^ 2 * x := by
    have hh := mul_le_mul hj2 hx (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg j)
    nlinarith only [hh]
  have htLow : 1 / sqrt β ≤ (j ^ 2 * x) / sqrt β :=
    div_le_div_of_nonneg_right (by linarith only [hX]) hσ.le
  have htime := activation_time_bounds (a := 1) (H := 1) (β := β) (x := x) (X := j ^ 2 * x)
    (by norm_num) (by norm_num) (by norm_num) hxp (by positivity) hβx hβx₂
  norm_num only [mul_one, sqrt_one, div_one] at htime
  have htUp : (j ^ 2 * x) / sqrt β ≤ 2 * j ^ 2 * x ^ 2 := by nlinarith only [htime.2]
  have hy : 0 < 1 / (j ^ 2 * x) := by positivity
  have hy₂ : 1 / (j ^ 2 * x) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < j ^ 2 * x)).2
    nlinarith only [hX]
  exact ⟨hβ, hβsmall, hσ, hσsmall, htLow, htUp, hy, hy₂⟩

/-- The source polynomial horizon contains the target activation time. -/
theorem source_activation_within_horizon {j x β C : ℝ}
    (hj : 3 ≤ j) (hx : 8 ≤ x) (hC : 2 ≤ C)
    (hβx : 1 / 2 ≤ β * x ^ 2) (hβx₂ : β * x ^ 2 ≤ 2) :
    1 ≤ C * (1 + j ^ 2 * x ^ 2) ∧
      (j ^ 2 * x) / sqrt β ≤ C * (1 + j ^ 2 * x ^ 2) ∧
      β * ((j ^ 2 * x) / sqrt β) ^ 2 = (j ^ 2 * x) ^ 2 := by
  obtain ⟨hβ, _, _, _, _, ht, _, _⟩ := source_activation_ode_guards hj hx hβx hβx₂
  have hn : 0 ≤ j ^ 2 * x ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hC (by nlinarith only [hn] : 0 ≤ 1 + j ^ 2 * x ^ 2)
  refine ⟨by nlinarith only [hh, hn], by nlinarith only [ht, hh], ?_⟩
  rw [div_pow, sq_sqrt hβ.le]
  field_simp

end EulerPacketScaleActivation

end

end


section EulerChunkUnit

/-! Actual cylinder Sobolev multiplication at every fixed integer order q ≥ 6. -/

noncomputable section

namespace EulerGeneralCylinderAlgebra

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerCylinderCoordinates
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
open scoped ENNReal NNReal ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- An explicit low-derivative tensor embedding constant for fixed Sobolev order q. -/
def lowDerivativeConstant (q : ℕ) : ℝ := (4 : ℝ) ^ q * 85 * cylinderEmbeddingConstant period

/-- The low-derivative embedding constant is nonnegative. -/
theorem lowDerivativeConstant_nonneg (q : ℕ) : 0 ≤ lowDerivativeConstant period q :=
  mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) (cylinderEmbeddingConstant_nonneg period)

/-- Three additional derivatives control the H³ norm of an arbitrary derivative word. -/
theorem word_H3_le_Hq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q m : ℕ} (hm : m + 3 ≤ q) (w : Fin m → Fin 4) (f : LiftDomain period → F) :
    liftSobolevNorm period 3 (iteratedFieldDerivative period w f) ≤ 85 * liftSobolevNorm period q f := by
  have hA : (∑ n ∈ Finset.range (3 + 1), ∑ v : Fin n → Fin 4,
      (eLpNorm (iteratedFieldDerivative period v (iteratedFieldDerivative period w f)) 2
        (liftMeasure period)).toReal) ≤
      ∑ n ∈ Finset.range (3 + 1), ∑ _v : Fin n → Fin 4, liftSobolevNorm period q f := by
    apply Finset.sum_le_sum
    intro n hn
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨u, hu⟩ := iteratedFieldDerivative_comp_exists period v w f
    rw [hu]
    exact word_L2_le_liftSobolevNorm period (by have := Finset.mem_range.1 hn; omega) u f
  apply hA.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Finset.sum_range_succ]
  ring

/-- Actual derivative words with three derivatives to spare are uniformly bounded pointwise. -/
theorem word_pointwise_le_Hq {q m : ℕ} (hm : m + 3 ≤ q) (w : Fin m → Fin 4)
    (f : LiftDomain period → ℂ) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ q, ∀ u : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖iteratedFieldDerivative period w f x‖ ≤
      cylinderEmbeddingConstant period * (85 * liftSobolevNorm period q f) := by
  have hA := cylinder_pointwise_le_H3 period (iteratedFieldDerivative period w f)
    (iteratedFieldDerivative_smooth period w f hf)
    (fun j hj v => word_memLp period (by omega : m + j ≤ q) v w f hfL2) x
  exact hA.trans (mul_le_mul_of_nonneg_left (word_H3_le_Hq period hm w f)
    (cylinderEmbeddingConstant_nonneg period))

/-- The actual low-order Fréchet tensor is bounded by the fixed-order cylinder Sobolev norm. -/
theorem tensor_low_le_Hq {q m : ℕ} (hm : m + 3 ≤ q) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ q, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖iteratedFDeriv ℝ m (euclideanLift period f x) 0‖ ≤
      lowDerivativeConstant period q * liftSobolevNorm period q f := by
  have hA := euclideanLift_tensor_norm_le period m f hf x 0
  simp only [euclideanLift_zero] at hA
  have hB := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (Fin m → Fin 4))) =>
    word_pointwise_le_Hq period hm w f hf hfL2 x)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hB
  have hp : (4 : ℝ) ^ m ≤ 4 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC := mul_le_mul_of_nonneg_right hp (mul_nonneg
    (cylinderEmbeddingConstant_nonneg period)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 85) (liftSobolevNorm_nonneg period q f)))
  exact hA.trans (hB.trans (hC.trans_eq (by unfold lowDerivativeConstant; ring)))

omit [Fact (0 < period)] in
/-- Every tensor through the fixed Sobolev order is dominated by the actual derivative envelope. -/
theorem tensor_le_totalMagnitude {q n : ℕ} (hn : n ≤ q) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    ‖iteratedFDeriv ℝ n (euclideanLift period f x) 0‖ ≤ totalMagnitude period q f x := by
  have hA := euclideanLift_tensor_norm_le period n f hf x 0
  simp only [euclideanLift_zero] at hA
  exact hA.trans (wordMagnitude_le_total period q n hn f x)

/-- The square-integrable envelope obtained by putting one factor in L∞ and the other in L². -/
def productEnvelope (q : ℕ) (f g : LiftDomain period → ℂ) : LiftDomain period → ℝ :=
  liftSobolevNorm period q f • totalMagnitude period q g +
    liftSobolevNorm period q g • totalMagnitude period q f

/-- The product envelope is pointwise nonnegative. -/
theorem productEnvelope_nonneg (q : ℕ) (f g : LiftDomain period → ℂ) (x : LiftDomain period) :
    0 ≤ productEnvelope period q f g x :=
  add_nonneg (mul_nonneg (liftSobolevNorm_nonneg period q f) (totalMagnitude_nonneg period q g x))
    (mul_nonneg (liftSobolevNorm_nonneg period q g) (totalMagnitude_nonneg period q f x))

/-- In every Leibniz term through order q≥6, one factor has three spare derivatives. -/
theorem product_tensor_term_le {q n j : ℕ} (hq : 6 ≤ q) (hn : n ≤ q) (hj : j ≤ n)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ q, ∀ w : Fin k → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ w : Fin k → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖iteratedFDeriv ℝ j (euclideanLift period f x) 0‖ *
      ‖iteratedFDeriv ℝ (n - j) (euclideanLift period g x) 0‖ ≤
        lowDerivativeConstant period q * productEnvelope period q f g x := by
  by_cases hjlow : j + 3 ≤ q
  · have hA := mul_le_mul (tensor_low_le_Hq period hjlow f hf hfL2 x)
      (tensor_le_totalMagnitude period (by omega : n - j ≤ q) g hg x) (norm_nonneg _)
      (mul_nonneg (lowDerivativeConstant_nonneg period q) (liftSobolevNorm_nonneg period q f))
    have hB : liftSobolevNorm period q f * totalMagnitude period q g x ≤ productEnvelope period q f g x :=
      le_add_of_nonneg_right (mul_nonneg (liftSobolevNorm_nonneg period q g) (totalMagnitude_nonneg period q f x))
    rw [mul_assoc] at hA
    exact hA.trans (mul_le_mul_of_nonneg_left hB (lowDerivativeConstant_nonneg period q))
  · have hA := mul_le_mul (tensor_le_totalMagnitude period (by omega : j ≤ q) f hf x)
      (tensor_low_le_Hq period (by omega : n - j + 3 ≤ q) g hg hgL2 x) (norm_nonneg _)
      (totalMagnitude_nonneg period q f x)
    have hB : liftSobolevNorm period q g * totalMagnitude period q f x ≤ productEnvelope period q f g x :=
      le_add_of_nonneg_left (mul_nonneg (liftSobolevNorm_nonneg period q f) (totalMagnitude_nonneg period q g x))
    have hC := mul_le_mul_of_nonneg_left hB (lowDerivativeConstant_nonneg period q)
    exact hA.trans ((by ring : _ = lowDerivativeConstant period q *
      (liftSobolevNorm period q g * totalMagnitude period q f x)).trans_le hC)

/-- Every actual product derivative is bounded pointwise by the low/high Sobolev envelope. -/
theorem product_word_pointwise_le {q n : ℕ} (hq : 6 ≤ q) (hn : n ≤ q) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖iteratedFieldDerivative period w (f * g) x‖ ≤
      (2 : ℝ) ^ q * lowDerivativeConstant period q * productEnvelope period q f g x := by
  have he := euclideanLift_iteratedFieldDerivative period w (f * g)
    (EulerCylinderAlgebra.product_smooth period f g hf hg) x 0
  rw [euclideanLift_zero] at he
  rw [he]
  have hA := (iteratedFDeriv ℝ n (euclideanLift period (f * g) x) 0).le_opNorm
    (fun j => EuclideanSpace.single (w j) (1 : ℝ))
  simp only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at hA
  have hB := norm_iteratedFDeriv_mul_le (euclideanLift_smooth period f hf x)
    (euclideanLift_smooth period g hg x) 0 (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hC : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (euclideanLift period f x) 0‖ *
      ‖iteratedFDeriv ℝ (n - j) (euclideanLift period g x) 0‖) ≤
        2 ^ n * (lowDerivativeConstant period q * productEnvelope period q f g x) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          (lowDerivativeConstant period q * productEnvelope period q f g x) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (product_tensor_term_le period hq hn
          (by simpa using Finset.mem_range.1 hj) f g hf hg hfL2 hgL2 x) (Nat.cast_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n
  have hp : (2 : ℝ) ^ n ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hn
  have hD := mul_le_mul_of_nonneg_right hp (mul_nonneg
    (lowDerivativeConstant_nonneg period q) (productEnvelope_nonneg period q f g x))
  exact hA.trans (hB.trans (hC.trans (hD.trans_eq (mul_assoc _ _ _).symm)))

/-- The actual low/high envelope is square-integrable. -/
theorem productEnvelope_memLp (q : ℕ) (f g : LiftDomain period → ℂ)
    (hfL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    MemLp (productEnvelope period q f g) 2 (liftMeasure period) :=
  ((totalMagnitude_memLp period q g hgL2).const_smul (liftSobolevNorm period q f)).add
    ((totalMagnitude_memLp period q f hfL2).const_smul (liftSobolevNorm period q g))

/-- The L² norm of the low/high envelope is bounded by twice the product of Sobolev norms. -/
theorem productEnvelope_L2_le (q : ℕ) (f g : LiftDomain period → ℂ)
    (hfL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    ‖(productEnvelope_memLp period q f g hfL2 hgL2).toLp (productEnvelope period q f g)‖ ≤
      2 * liftSobolevNorm period q f * liftSobolevNorm period q g := by
  change ‖liftSobolevNorm period q f • (totalMagnitude_memLp period q g hgL2).toLp _ +
    liftSobolevNorm period q g • (totalMagnitude_memLp period q f hfL2).toLp _‖ ≤ _
  have hA := norm_add_le
    (liftSobolevNorm period q f • (totalMagnitude_memLp period q g hgL2).toLp (totalMagnitude period q g))
    (liftSobolevNorm period q g • (totalMagnitude_memLp period q f hfL2).toLp (totalMagnitude period q f))
  simp only [norm_smul, Real.norm_of_nonneg (liftSobolevNorm_nonneg period q f),
    Real.norm_of_nonneg (liftSobolevNorm_nonneg period q g)] at hA
  have hB := add_le_add
    (mul_le_mul_of_nonneg_left (totalMagnitude_L2_le period q g hgL2) (liftSobolevNorm_nonneg period q f))
    (mul_le_mul_of_nonneg_left (totalMagnitude_L2_le period q f hfL2) (liftSobolevNorm_nonneg period q g))
  exact hA.trans (hB.trans_eq (by ring))

/-- Every derivative word through order q of the actual product belongs to L². -/
theorem product_word_memLp {q n : ℕ} (hq : 6 ≤ q) (hn : n ≤ q) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period w (f * g)) 2 (liftMeasure period) := by
  apply (productEnvelope_memLp period q f g hfL2 hgL2).of_le_mul
    ((smoothField_continuous period _ (iteratedFieldDerivative_smooth period w (f * g)
      (EulerCylinderAlgebra.product_smooth period f g hf hg))).aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (productEnvelope_nonneg period q f g x)]
  exact product_word_pointwise_le period hq hn w f g hf hg hfL2 hgL2 x

/-- Every product derivative has an explicit L² bound by the product of fixed-order Sobolev norms. -/
theorem product_word_L2_le {q n : ℕ} (hq : 6 ≤ q) (hn : n ≤ q) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    (eLpNorm (iteratedFieldDerivative period w (f * g)) 2 (liftMeasure period)).toReal ≤
      ((2 : ℝ) ^ q * lowDerivativeConstant period q * 2) *
        liftSobolevNorm period q f * liftSobolevNorm period q g := by
  have henv := productEnvelope_memLp period q f g hfL2 hgL2
  have hA := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := liftMeasure period)
    (Filter.Eventually.of_forall (fun x => show ‖iteratedFieldDerivative period w (f * g) x‖ ≤
      ((2 : ℝ) ^ q * lowDerivativeConstant period q) * ‖productEnvelope period q f g x‖ by
        rw [Real.norm_of_nonneg (productEnvelope_nonneg period q f g x)]
        exact product_word_pointwise_le period hq hn w f g hf hg hfL2 hgL2 x)) (2 : ℝ≥0∞)
  have hc : 0 ≤ (2 : ℝ) ^ q * lowDerivativeConstant period q :=
    mul_nonneg (pow_nonneg (by norm_num) _) (lowDerivativeConstant_nonneg period q)
  have hfin : ENNReal.ofReal ((2 : ℝ) ^ q * lowDerivativeConstant period q) *
      eLpNorm (productEnvelope period q f g) 2 (liftMeasure period) ≠ ⊤ := by finiteness
  have hB := ENNReal.toReal_mono hfin hA
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hB
  have hC := mul_le_mul_of_nonneg_left (productEnvelope_L2_le period q f g hfL2 hgL2) hc
  rw [Lp.norm_toLp] at hC
  exact hB.trans (hC.trans_eq (by ring))

/-- A finite explicit algebra constant for each fixed Sobolev order. -/
def algebraConstant (q : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (q + 1), (4 : ℝ) ^ n) * ((2 : ℝ) ^ q * lowDerivativeConstant period q * 2)

/-- The fixed-order algebra constant is nonnegative. -/
theorem algebraConstant_nonneg (q : ℕ) : 0 ≤ algebraConstant period q := by
  unfold algebraConstant
  exact mul_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _)
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (lowDerivativeConstant_nonneg period q)) (by norm_num))

/-- The genuine complex cylinder Sobolev algebra estimate at every integer order q≥6. -/
theorem cylinder_Hq_algebra {q : ℕ} (hq : 6 ≤ q) (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    liftSobolevNorm period q (f * g) ≤
      algebraConstant period q * liftSobolevNorm period q f * liftSobolevNorm period q g := by
  have hA : liftSobolevNorm period q (f * g) ≤
      ∑ n ∈ Finset.range (q + 1), ∑ _w : Fin n → Fin 4,
        ((2 : ℝ) ^ q * lowDerivativeConstant period q * 2) *
          liftSobolevNorm period q f * liftSobolevNorm period q g := by
    apply Finset.sum_le_sum
    intro n hn
    apply Finset.sum_le_sum
    intro w _
    exact product_word_L2_le period hq (by have := Finset.mem_range.1 hn; omega) w f g hf hg hfL2 hgL2
  apply hA.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.sum_mul]
  unfold algebraConstant
  ring

end EulerGeneralCylinderAlgebra
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual real and scalar-vector cylinder multiplication at every fixed Sobolev order q≥6. -/

noncomputable section

namespace EulerGeneralCylinderAlgebra

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerLiftedGradientSpace EulerMetricTransport
  EulerRealCylinder EulerVectorCylinder
open scoped ENNReal NNReal ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual real cylinder algebra estimate at every fixed order q≥6. -/
theorem real_cylinder_Hq_algebra {q : ℕ} (hq : 6 ≤ q) (f g : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    liftSobolevNorm period q (f * g) ≤
      algebraConstant period q * liftSobolevNorm period q f * liftSobolevNorm period q g := by
  have h := cylinder_Hq_algebra period hq (complexField period f) (complexField period g)
    (complexField_smooth period f hf) (complexField_smooth period g hg)
    (fun j hj w => by rw [complexField_word period w f hf]; exact complexField_memLp period _ (hfL2 j hj w))
    (fun j hj w => by rw [complexField_word period w g hg]; exact complexField_memLp period _ (hgL2 j hj w))
  have he : complexField period f * complexField period g = complexField period (f * g) := by
    ext x
    exact (Complex.ofReal_mul _ _).symm
  rw [he, complexField_sobolevNorm period q (f * g) (fun x => (hf x).mul (hg x)),
    complexField_sobolevNorm period q f hf, complexField_sobolevNorm period q g hg] at h
  exact h

/-- Every real product derivative through order q is genuinely square-integrable. -/
theorem real_product_word_memLp {q n : ℕ} (hq : 6 ≤ q) (hn : n ≤ q) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period w (f * g)) 2 (liftMeasure period) := by
  have h := product_word_memLp period hq hn w (complexField period f) (complexField period g)
    (complexField_smooth period f hf) (complexField_smooth period g hg)
    (fun j hj v => by rw [complexField_word period v f hf]; exact complexField_memLp period _ (hfL2 j hj v))
    (fun j hj v => by rw [complexField_word period v g hg]; exact complexField_memLp period _ (hgL2 j hj v))
  have he : complexField period f * complexField period g = complexField period (f * g) := by
    ext x
    exact (Complex.ofReal_mul _ _).symm
  rw [he, complexField_word period w (f * g) (fun x => (hf x).mul (hg x))] at h
  apply h.of_le
    ((smoothField_continuous period _ (iteratedFieldDerivative_smooth period w (f * g)
      (fun x => (hf x).mul (hg x)))).aestronglyMeasurable)
  filter_upwards [] with x
  exact (Complex.norm_real _).ge

/-- Every scalar-vector product derivative through order q is genuinely in L². -/
theorem scalar_vector_product_word_memLp {q n : ℕ} (hq : 6 ≤ q) (hn : n ≤ q) (d : ℕ)
    (w : Fin n → Fin 4) (f : LiftDomain period → ℝ) (g : LiftDomain period → Domain d)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period w (fun x => f x • g x)) 2 (liftMeasure period) := by
  apply MemLp.of_eval_piLp
  intro i
  have h := real_product_word_memLp period hq hn w f (coordinate d i ∘ g) hf
    (postcomp_smooth period _ g hg) hfL2
    (fun j hj v => postcomp_word_memLp period hj _ g hg hgL2 v)
  rw [← coordinate_smul period d i f g] at h
  have he : (fun x => iteratedFieldDerivative period w (fun x => f x • g x) x i) =
      iteratedFieldDerivative period w (coordinate d i ∘ (fun x => f x • g x)) := by
    funext x
    exact (coordinate_word period d i w (fun x => f x • g x) (fun x => (hf x).smul (hg x)) x).symm
  rw [he]
  exact h

/-- Multiplication of an actual vector field by a scalar field is bounded in every Hq, q≥6. -/
theorem cylinder_Hq_scalar_vector_product {q : ℕ} (hq : 6 ≤ q) (d : ℕ)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Domain d)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    liftSobolevNorm period q (fun x => f x • g x) ≤
      ((d : ℝ) * algebraConstant period q) * liftSobolevNorm period q f * liftSobolevNorm period q g := by
  have hs : ∀ x, ContDiff ℝ ∞ (localFieldLift period (fun x => f x • g x) x) :=
    fun x => (hf x).smul (hg x)
  have hcomp (i : Fin d) : ∀ j ≤ q, ∀ v : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period v (coordinate d i ∘ g)) 2 (liftMeasure period) :=
    fun j hj v => postcomp_word_memLp period hj _ g hg hgL2 v
  have hA := vector_sobolevNorm_le_sum_coordinates period d q (fun x => f x • g x) hs
    (fun i j hj v => by
      rw [coordinate_smul]
      exact real_product_word_memLp period hq hj v f (coordinate d i ∘ g) hf
        (postcomp_smooth period _ g hg) hfL2 (hcomp i))
  have hB (i : Fin d) : liftSobolevNorm period q (coordinate d i ∘ (fun x => f x • g x)) ≤
      algebraConstant period q * liftSobolevNorm period q f * liftSobolevNorm period q g := by
    rw [coordinate_smul]
    have h := real_cylinder_Hq_algebra period hq f (coordinate d i ∘ g) hf
      (postcomp_smooth period _ g hg) hfL2 (hcomp i)
    exact h.trans (mul_le_mul_of_nonneg_left
      (postcomp_sobolevNorm_le period q _ (coordinate_norm_le d i) g hg hgL2)
      (mul_nonneg (algebraConstant_nonneg period q) (liftSobolevNorm_nonneg period q f)))
  have hC := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hB i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hC
  exact hA.trans (hC.trans_eq (by ring))

end EulerGeneralCylinderAlgebra
end
end EulerChunkUnit

section EulerChunkUnit

/-! The additional H⁵ cylinder algebra estimate needed for the base transport commutator. -/

noncomputable section

namespace EulerH5CylinderAlgebra

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerCylinderCoordinates
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives EulerGeneralCylinderAlgebra
open scoped ENNReal NNReal ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- In every Leibniz term through order q≥5, one factor has three spare derivatives. -/
theorem product_tensor_term_le {q n j : ℕ} (hq : 5 ≤ q) (hn : n ≤ q) (hj : j ≤ n)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ q, ∀ w : Fin k → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ w : Fin k → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖iteratedFDeriv ℝ j (euclideanLift period f x) 0‖ *
      ‖iteratedFDeriv ℝ (n - j) (euclideanLift period g x) 0‖ ≤
        lowDerivativeConstant period q * productEnvelope period q f g x := by
  by_cases hjlow : j + 3 ≤ q
  · have hA := mul_le_mul (tensor_low_le_Hq period hjlow f hf hfL2 x)
      (tensor_le_totalMagnitude period (by omega : n - j ≤ q) g hg x) (norm_nonneg _)
      (mul_nonneg (lowDerivativeConstant_nonneg period q) (liftSobolevNorm_nonneg period q f))
    have hB : liftSobolevNorm period q f * totalMagnitude period q g x ≤ productEnvelope period q f g x :=
      le_add_of_nonneg_right (mul_nonneg (liftSobolevNorm_nonneg period q g) (totalMagnitude_nonneg period q f x))
    rw [mul_assoc] at hA
    exact hA.trans (mul_le_mul_of_nonneg_left hB (lowDerivativeConstant_nonneg period q))
  · have hA := mul_le_mul (tensor_le_totalMagnitude period (by omega : j ≤ q) f hf x)
      (tensor_low_le_Hq period (by omega : n - j + 3 ≤ q) g hg hgL2 x) (norm_nonneg _)
      (totalMagnitude_nonneg period q f x)
    have hB : liftSobolevNorm period q g * totalMagnitude period q f x ≤ productEnvelope period q f g x :=
      le_add_of_nonneg_left (mul_nonneg (liftSobolevNorm_nonneg period q f) (totalMagnitude_nonneg period q g x))
    have hC := mul_le_mul_of_nonneg_left hB (lowDerivativeConstant_nonneg period q)
    exact hA.trans ((by ring : _ = lowDerivativeConstant period q *
      (liftSobolevNorm period q g * totalMagnitude period q f x)).trans_le hC)


/-- Every actual product derivative is bounded pointwise by the low/high Sobolev envelope. -/
theorem product_word_pointwise_le {q n : ℕ} (hq : 5 ≤ q) (hn : n ≤ q) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖iteratedFieldDerivative period w (f * g) x‖ ≤
      (2 : ℝ) ^ q * lowDerivativeConstant period q * productEnvelope period q f g x := by
  have he := euclideanLift_iteratedFieldDerivative period w (f * g)
    (EulerCylinderAlgebra.product_smooth period f g hf hg) x 0
  rw [euclideanLift_zero] at he
  rw [he]
  have hA := (iteratedFDeriv ℝ n (euclideanLift period (f * g) x) 0).le_opNorm
    (fun j => EuclideanSpace.single (w j) (1 : ℝ))
  simp only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at hA
  have hB := norm_iteratedFDeriv_mul_le (euclideanLift_smooth period f hf x)
    (euclideanLift_smooth period g hg x) 0 (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hC : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (euclideanLift period f x) 0‖ *
      ‖iteratedFDeriv ℝ (n - j) (euclideanLift period g x) 0‖) ≤
        2 ^ n * (lowDerivativeConstant period q * productEnvelope period q f g x) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          (lowDerivativeConstant period q * productEnvelope period q f g x) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (product_tensor_term_le period hq hn
          (by simpa using Finset.mem_range.1 hj) f g hf hg hfL2 hgL2 x) (Nat.cast_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n
  have hp : (2 : ℝ) ^ n ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hn
  have hD := mul_le_mul_of_nonneg_right hp (mul_nonneg
    (lowDerivativeConstant_nonneg period q) (productEnvelope_nonneg period q f g x))
  exact hA.trans (hB.trans (hC.trans (hD.trans_eq (mul_assoc _ _ _).symm)))


/-- Every derivative word through order q of the actual product belongs to L². -/
theorem product_word_memLp {q n : ℕ} (hq : 5 ≤ q) (hn : n ≤ q) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period w (f * g)) 2 (liftMeasure period) := by
  apply (productEnvelope_memLp period q f g hfL2 hgL2).of_le_mul
    ((smoothField_continuous period _ (iteratedFieldDerivative_smooth period w (f * g)
      (EulerCylinderAlgebra.product_smooth period f g hf hg))).aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (productEnvelope_nonneg period q f g x)]
  exact product_word_pointwise_le period hq hn w f g hf hg hfL2 hgL2 x


/-- Every product derivative has an explicit L² bound by the product of fixed-order Sobolev norms. -/
theorem product_word_L2_le {q n : ℕ} (hq : 5 ≤ q) (hn : n ≤ q) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    (eLpNorm (iteratedFieldDerivative period w (f * g)) 2 (liftMeasure period)).toReal ≤
      ((2 : ℝ) ^ q * lowDerivativeConstant period q * 2) *
        liftSobolevNorm period q f * liftSobolevNorm period q g := by
  have henv := productEnvelope_memLp period q f g hfL2 hgL2
  have hA := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := liftMeasure period)
    (Filter.Eventually.of_forall (fun x => show ‖iteratedFieldDerivative period w (f * g) x‖ ≤
      ((2 : ℝ) ^ q * lowDerivativeConstant period q) * ‖productEnvelope period q f g x‖ by
        rw [Real.norm_of_nonneg (productEnvelope_nonneg period q f g x)]
        exact product_word_pointwise_le period hq hn w f g hf hg hfL2 hgL2 x)) (2 : ℝ≥0∞)
  have hc : 0 ≤ (2 : ℝ) ^ q * lowDerivativeConstant period q :=
    mul_nonneg (pow_nonneg (by norm_num) _) (lowDerivativeConstant_nonneg period q)
  have hfin : ENNReal.ofReal ((2 : ℝ) ^ q * lowDerivativeConstant period q) *
      eLpNorm (productEnvelope period q f g) 2 (liftMeasure period) ≠ ⊤ := by finiteness
  have hB := ENNReal.toReal_mono hfin hA
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hB
  have hC := mul_le_mul_of_nonneg_left (productEnvelope_L2_le period q f g hfL2 hgL2) hc
  rw [Lp.norm_toLp] at hC
  exact hB.trans (hC.trans_eq (by ring))


/-- The genuine complex cylinder Sobolev algebra estimate at every integer order q≥5. -/
theorem cylinder_Hq_algebra {q : ℕ} (hq : 5 ≤ q) (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ q, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    liftSobolevNorm period q (f * g) ≤
      algebraConstant period q * liftSobolevNorm period q f * liftSobolevNorm period q g := by
  have hA : liftSobolevNorm period q (f * g) ≤
      ∑ n ∈ Finset.range (q + 1), ∑ _w : Fin n → Fin 4,
        ((2 : ℝ) ^ q * lowDerivativeConstant period q * 2) *
          liftSobolevNorm period q f * liftSobolevNorm period q g := by
    apply Finset.sum_le_sum
    intro n hn
    apply Finset.sum_le_sum
    intro w _
    exact product_word_L2_le period hq (by have := Finset.mem_range.1 hn; omega) w f g hf hg hfL2 hgL2
  apply hA.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.sum_mul]
  unfold algebraConstant
  ring


end EulerH5CylinderAlgebra
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual real and scalar-vector cylinder multiplication at every fixed Sobolev order q≥5. -/

noncomputable section

namespace EulerH5CylinderAlgebra

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerLiftedGradientSpace EulerMetricTransport
  EulerRealCylinder EulerVectorCylinder EulerGeneralCylinderAlgebra
open scoped ENNReal NNReal ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual real cylinder algebra estimate at every fixed order q≥5. -/
theorem real_cylinder_Hq_algebra {q : ℕ} (hq : 5 ≤ q) (f g : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    liftSobolevNorm period q (f * g) ≤
      algebraConstant period q * liftSobolevNorm period q f * liftSobolevNorm period q g := by
  have h := cylinder_Hq_algebra period hq (complexField period f) (complexField period g)
    (complexField_smooth period f hf) (complexField_smooth period g hg)
    (fun j hj w => by rw [complexField_word period w f hf]; exact complexField_memLp period _ (hfL2 j hj w))
    (fun j hj w => by rw [complexField_word period w g hg]; exact complexField_memLp period _ (hgL2 j hj w))
  have he : complexField period f * complexField period g = complexField period (f * g) := by
    ext x
    exact (Complex.ofReal_mul _ _).symm
  rw [he, complexField_sobolevNorm period q (f * g) (fun x => (hf x).mul (hg x)),
    complexField_sobolevNorm period q f hf, complexField_sobolevNorm period q g hg] at h
  exact h

/-- Every real product derivative through order q is genuinely square-integrable. -/
theorem real_product_word_memLp {q n : ℕ} (hq : 5 ≤ q) (hn : n ≤ q) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period w (f * g)) 2 (liftMeasure period) := by
  have h := product_word_memLp period hq hn w (complexField period f) (complexField period g)
    (complexField_smooth period f hf) (complexField_smooth period g hg)
    (fun j hj v => by rw [complexField_word period v f hf]; exact complexField_memLp period _ (hfL2 j hj v))
    (fun j hj v => by rw [complexField_word period v g hg]; exact complexField_memLp period _ (hgL2 j hj v))
  have he : complexField period f * complexField period g = complexField period (f * g) := by
    ext x
    exact (Complex.ofReal_mul _ _).symm
  rw [he, complexField_word period w (f * g) (fun x => (hf x).mul (hg x))] at h
  apply h.of_le
    ((smoothField_continuous period _ (iteratedFieldDerivative_smooth period w (f * g)
      (fun x => (hf x).mul (hg x)))).aestronglyMeasurable)
  filter_upwards [] with x
  exact (Complex.norm_real _).ge

/-- Every scalar-vector product derivative through order q is genuinely in L². -/
theorem scalar_vector_product_word_memLp {q n : ℕ} (hq : 5 ≤ q) (hn : n ≤ q) (d : ℕ)
    (w : Fin n → Fin 4) (f : LiftDomain period → ℝ) (g : LiftDomain period → Domain d)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period w (fun x => f x • g x)) 2 (liftMeasure period) := by
  apply MemLp.of_eval_piLp
  intro i
  have h := real_product_word_memLp period hq hn w f (coordinate d i ∘ g) hf
    (postcomp_smooth period _ g hg) hfL2
    (fun j hj v => postcomp_word_memLp period hj _ g hg hgL2 v)
  rw [← coordinate_smul period d i f g] at h
  have he : (fun x => iteratedFieldDerivative period w (fun x => f x • g x) x i) =
      iteratedFieldDerivative period w (coordinate d i ∘ (fun x => f x • g x)) := by
    funext x
    exact (coordinate_word period d i w (fun x => f x • g x) (fun x => (hf x).smul (hg x)) x).symm
  rw [he]
  exact h

/-- Multiplication of an actual vector field by a scalar field is bounded in every Hq, q≥5. -/
theorem cylinder_Hq_scalar_vector_product {q : ℕ} (hq : 5 ≤ q) (d : ℕ)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Domain d)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    liftSobolevNorm period q (fun x => f x • g x) ≤
      ((d : ℝ) * algebraConstant period q) * liftSobolevNorm period q f * liftSobolevNorm period q g := by
  have hs : ∀ x, ContDiff ℝ ∞ (localFieldLift period (fun x => f x • g x) x) :=
    fun x => (hf x).smul (hg x)
  have hcomp (i : Fin d) : ∀ j ≤ q, ∀ v : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period v (coordinate d i ∘ g)) 2 (liftMeasure period) :=
    fun j hj v => postcomp_word_memLp period hj _ g hg hgL2 v
  have hA := vector_sobolevNorm_le_sum_coordinates period d q (fun x => f x • g x) hs
    (fun i j hj v => by
      rw [coordinate_smul]
      exact real_product_word_memLp period hq hj v f (coordinate d i ∘ g) hf
        (postcomp_smooth period _ g hg) hfL2 (hcomp i))
  have hB (i : Fin d) : liftSobolevNorm period q (coordinate d i ∘ (fun x => f x • g x)) ≤
      algebraConstant period q * liftSobolevNorm period q f * liftSobolevNorm period q g := by
    rw [coordinate_smul]
    have h := real_cylinder_Hq_algebra period hq f (coordinate d i ∘ g) hf
      (postcomp_smooth period _ g hg) hfL2 (hcomp i)
    exact h.trans (mul_le_mul_of_nonneg_left
      (postcomp_sobolevNorm_le period q _ (coordinate_norm_le d i) g hg hgL2)
      (mul_nonneg (algebraConstant_nonneg period q) (liftSobolevNorm_nonneg period q f)))
  have hC := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hB i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hC
  exact hA.trans (hC.trans_eq (by ring))

end EulerH5CylinderAlgebra
end
end EulerChunkUnit

section EulerChunkUnit


/-! External derivative blocks with a fixed Sobolev index. -/

noncomputable section

namespace EulerH6Pressure

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerJetProductBounds EulerPressureJetIdentities EulerPressureSpatialRegularity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]
variable {directions : Fin 4 → LiftTangent}

namespace SpatialJet

variable {period}

/-- Retain any prescribed lower order of an actual strong derivative jet. -/
def restrict {s : ℕ} {f : LiftL2 period} (J : EulerSpatialSobolevInverse.SpatialJet period directions s f)
    (q : ℕ) (hq : q ≤ s) : EulerSpatialSobolevInverse.SpatialJet period directions q f :=
  match q, J, hq with
  | 0, _, _ => .zero f
  | _ + 1, .zero _, h => False.elim (by omega)
  | q + 1, .succ df lower hd, h =>
      .succ df (fun i => restrict (lower i) q (by omega)) hd
termination_by s

theorem norm_unique {s : ℕ} {f g : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f)
    (K : EulerSpatialSobolevInverse.SpatialJet period directions s g) (hfg : f = g) :
    J.sobolevNorm = K.sobolevNorm := by
  rw [EulerSpatialSobolevInverse.SpatialJet.sobolevNorm_eq_sum_words,
    EulerSpatialSobolevInverse.SpatialJet.sobolevNorm_eq_sum_words]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro w _
  rw [EulerPressureJetIdentities.SpatialJet.word_unique J K hfg
    (by have := Finset.mem_range.mp hn; omega) (by have := Finset.mem_range.mp hn; omega) w]

/-- A derivative word carries the remaining genuine Sobolev jet. -/
def wordJet {q n : ℕ} {f : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions (q + n) f)
    (w : Fin n → Fin 4) :
    EulerSpatialSobolevInverse.SpatialJet period directions q (J.word w) :=
  match n, J, w with
  | 0, J, w => by simpa only [Nat.add_zero, EulerSpatialSobolevInverse.SpatialJet.word_zero] using J
  | n + 1, .succ _ lower _, w => by
      simpa only [EulerSpatialSobolevInverse.SpatialJet.word_succ] using
        wordJet (lower (w (Fin.last n))) (Fin.init w)
termination_by n

end SpatialJet

/-- The strong Sobolev norm of an L² field, set to zero off the Sobolev domain.
Every use below supplies an actual derivative jet, so its value is the genuine jet norm. -/
def sobolevSize (q : ℕ) (f : LiftL2 period) : ℝ := by
  classical
  exact if h : Nonempty (EulerSpatialSobolevInverse.SpatialJet period directions q f) then
    (Classical.choice h).sobolevNorm else 0

theorem sobolevSize_eq {q : ℕ} {f : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions q f) :
    sobolevSize period (directions := directions) q f = J.sobolevNorm := by
  unfold sobolevSize
  rw [dif_pos (show Nonempty (EulerSpatialSobolevInverse.SpatialJet period directions q f) from ⟨J⟩)]
  exact SpatialJet.norm_unique _ J rfl

/-- The external order-n block with a fixed base Sobolev index q. -/
def blockNorm {s : ℕ} {f : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f) (q n : ℕ) : ℝ :=
  Finset.sum (Finset.range (q + 1)) (fun r => levelNorm period J (n + r))

/-- Fixed-order coefficient multiplier blocks; the factor 2^q bounds the base Leibniz sums. -/
def coefficientBlock {s : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period directions s A) (q n : ℕ) : ℝ :=
  2 ^ q * Finset.sum (Finset.range (q + 1)) (fun r => boundLevel period K (n + r))

variable {period}

namespace CoefficientJet

/-- Retain the prescribed base order of an actual coefficient derivative tree. -/
def restrict {s : ℕ} {A : SmoothCoefficient period} (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (q : ℕ) (hq : q ≤ s) : EulerSpatialSobolevInverse.CoefficientJet period directions q A :=
  match q, K, hq with
  | 0, _, _ => .zero A
  | _ + 1, .zero _, h => False.elim (by omega)
  | q + 1, .succ dA lower hd, h =>
      .succ dA (fun i => restrict (lower i) q (by omega)) hd
termination_by s

end CoefficientJet

namespace SpatialJet

/-- The fixed-order strong jet of any valid external derivative word. -/
def derivativeJet {s q n : ℕ} {f : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f)
    (w : Fin n → Fin 4) (h : n + q ≤ s) :
    EulerSpatialSobolevInverse.SpatialJet period directions q (J.word w) := by
  let K := restrict J (q + n) (by omega)
  have hw : K.word w = J.word w :=
    EulerPressureJetIdentities.SpatialJet.word_unique K J rfl (by omega) (by omega) w
  exact hw ▸ wordJet K w

end SpatialJet

theorem sobolevSize_nonneg (q : ℕ) (f : LiftL2 period) :
    0 ≤ sobolevSize period (directions := directions) q f := by
  classical
  unfold sobolevSize
  split
  · exact EulerSpatialSobolevInverse.SpatialJet.nonneg _
  · exact le_rfl

theorem sobolevSize_add_le {q : ℕ} {f g : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions q f)
    (K : EulerSpatialSobolevInverse.SpatialJet period directions q g) :
    sobolevSize period (directions := directions) q (f + g) ≤
      sobolevSize period (directions := directions) q f + sobolevSize period (directions := directions) q g := by
  rw [sobolevSize_eq period (J.add K), sobolevSize_eq period J, sobolevSize_eq period K]
  exact J.add_norm_le K

theorem sobolevSize_sub_le {q : ℕ} {f g : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions q f)
    (K : EulerSpatialSobolevInverse.SpatialJet period directions q g) :
    sobolevSize period (directions := directions) q (f - g) ≤
      sobolevSize period (directions := directions) q f + sobolevSize period (directions := directions) q g := by
  rw [sobolevSize_eq period (J.sub K), sobolevSize_eq period J, sobolevSize_eq period K]
  exact J.sub_norm_le K

theorem blockNorm_nonneg {s q n : ℕ} {f : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f) : 0 ≤ blockNorm period J q n :=
  Finset.sum_nonneg (fun _ _ => levelNorm_nonneg J)

omit [Fact (0 < period)] in
theorem coefficientBlock_nonneg {s q n : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A) :
    0 ≤ coefficientBlock period K q n := by
  unfold coefficientBlock
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => boundLevel_nonneg K))

theorem blockNorm_truncate {s q n : ℕ} {f : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions (s + 1) f) (h : n + q ≤ s) :
    blockNorm period J.truncate q n = blockNorm period J q n := by
  apply Finset.sum_congr rfl
  intro r hr
  exact levelNorm_truncate J (by have := Finset.mem_range.mp hr; omega)

omit [Fact (0 < period)] in
theorem coefficientBlock_truncate {s q n : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions (s + 1) A) (h : n + q ≤ s) :
    coefficientBlock period K.truncate q n = coefficientBlock period K q n := by
  unfold coefficientBlock
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  exact boundLevel_truncate K (by have := Finset.mem_range.mp hr; omega)

theorem blockNorm_succ {s : ℕ} {f : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions (s + 1) f) (q n : ℕ) :
    blockNorm period J q (n + 1) =
      match J with
      | .succ _ lower _ => ∑ i, blockNorm period (lower i) q n := by
  cases J with
  | succ df lower hd =>
    unfold blockNorm
    have hi (r : ℕ) : n + 1 + r = (n + r) + 1 := by omega
    simp_rw [hi, levelNorm]
    rw [Finset.sum_comm]

omit [Fact (0 < period)] in
theorem coefficientBlock_succ {s : ℕ} {A : SmoothCoefficient period}
    (dA : Fin 4 → SmoothCoefficient period)
    (lower : ∀ i, EulerSpatialSobolevInverse.CoefficientJet period directions s (dA i))
    (hd : ∀ i x, (dA i).coefficient x = EulerTransportDerivatives.fieldDerivative period (directions i) A.coefficient x)
    (q n : ℕ) :
    coefficientBlock period (EulerSpatialSobolevInverse.CoefficientJet.succ (A := A) dA lower hd) q (n + 1) = ∑ i, coefficientBlock period (lower i) q n := by
  unfold coefficientBlock
  have hi (r : ℕ) : n + 1 + r = (n + r) + 1 := by omega
  simp_rw [hi, boundLevel]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem blockNorm_zero_eq_size {s q : ℕ} {f : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f) (h : q ≤ s) :
    blockNorm period J q 0 = sobolevSize period (directions := directions) q f := by
  rw [sobolevSize_eq period (SpatialJet.restrict J q h),
    EulerSpatialSobolevInverse.SpatialJet.sobolevNorm_eq_sum_words]
  unfold blockNorm
  apply Finset.sum_congr rfl
  intro r hr
  rw [Nat.zero_add, levelNorm_eq_words]
  apply Finset.sum_congr rfl
  intro w _
  rw [EulerPressureJetIdentities.SpatialJet.word_unique J (SpatialJet.restrict J q h)
    rfl (by have := Finset.mem_range.mp hr; omega) (by have := Finset.mem_range.mp hr; omega) w]

/-- A fixed-index block is exactly the sum of the Sobolev norms of the external words. -/
theorem blockNorm_eq_word_sizes {s q n : ℕ} {f : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f) (h : n + q ≤ s) :
    blockNorm period J q n = ∑ w : Fin n → Fin 4,
      sobolevSize period (directions := directions) q (J.word w) := by
  induction n generalizing s f with
  | zero =>
    rw [blockNorm_zero_eq_size J (by omega)]
    simp
  | succ n ih =>
    cases J with
    | zero => omega
    | succ df lower hd =>
      have heq : (∑ w : Fin (n + 1) → Fin 4, sobolevSize period (directions := directions) q
          ((EulerSpatialSobolevInverse.SpatialJet.succ df lower hd).word w)) =
          ∑ v : Fin 4 × (Fin n → Fin 4), sobolevSize period (directions := directions) q
            ((lower v.1).word v.2) :=
        Fintype.sum_equiv (EulerSpatialSobolevInverse.SpatialJet.wordSnocEquiv n)
          (fun w => sobolevSize period (directions := directions) q
            ((EulerSpatialSobolevInverse.SpatialJet.succ df lower hd).word w))
          (fun v => sobolevSize period (directions := directions) q ((lower v.1).word v.2))
          (fun _ => by rw [EulerSpatialSobolevInverse.SpatialJet.word_succ]; rfl)
      rw [Fintype.sum_prod_type] at heq
      rw [blockNorm_succ, heq]
      exact Finset.sum_congr rfl (fun i _ => ih (lower i) (by omega))

/-- The nonnegative lower-triangular convolution is bounded by the full product of sums. -/
theorem triangle_sum_le_product (q : ℕ) (A B : ℕ → ℝ)
    (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n) :
    (∑ r ∈ Finset.range (q + 1), ∑ l ∈ Finset.range (r + 1), A l * B (r - l)) ≤
      (∑ l ∈ Finset.range (q + 1), A l) * (∑ j ∈ Finset.range (q + 1), B j) := by
  let e : (Σ _r : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
  have hi : Set.InjOn e ((Finset.range (q + 1)).sigma (fun r => Finset.range (r + 1))) := by
    rintro ⟨r, l⟩ hx ⟨r', l'⟩ hy he
    have hx' := Finset.mem_sigma.mp hx
    have hy' := Finset.mem_sigma.mp hy
    have hl := Finset.mem_range.mp hx'.2
    have hl' := Finset.mem_range.mp hy'.2
    change l < r + 1 at hl
    change l' < r' + 1 at hl'
    have heq : l = l' ∧ r - l = r' - l' := Prod.mk.inj he
    have hll : l = l' := heq.1
    have hrr : r = r' := by omega
    subst l'
    subst r'
    rfl
  have himg : Finset.image e ((Finset.range (q + 1)).sigma (fun r => Finset.range (r + 1))) ⊆
      (Finset.range (q + 1)) ×ˢ (Finset.range (q + 1)) := by
    intro p hp
    obtain ⟨⟨r, l⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    have hx' := Finset.mem_sigma.mp hx
    have hr := Finset.mem_range.mp hx'.1
    have hl := Finset.mem_range.mp hx'.2
    change r < q + 1 at hr
    change l < r + 1 at hl
    simp only [e, Finset.mem_product, Finset.mem_range]
    omega
  calc
    _ = ∑ p ∈ (Finset.range (q + 1)).sigma (fun r => Finset.range (r + 1)),
        A p.2 * B (p.1 - p.2) := Finset.sum_sigma' _ _ _
    _ ≤ ∑ p ∈ (Finset.range (q + 1)) ×ˢ (Finset.range (q + 1)), A p.1 * B p.2 :=
      Finset.sum_le_sum_of_injOn e hi himg (fun _ _ => le_rfl)
        (fun p _ _ => mul_nonneg (hA p.1) (hB p.2))
    _ = _ := by rw [Finset.sum_product, ← Finset.sum_mul_sum]

/-- The fixed base-order Leibniz estimate has a constant independent of all external orders. -/
theorem base_convolution_bound (q : ℕ) (A B : ℕ → ℝ)
    (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n) :
    (∑ r ∈ Finset.range (q + 1), leibnizConvolution A B r) ≤
      (2 : ℝ) ^ q * (∑ l ∈ Finset.range (q + 1), A l) *
        (∑ j ∈ Finset.range (q + 1), B j) := by
  calc
    _ ≤ ∑ r ∈ Finset.range (q + 1), ∑ l ∈ Finset.range (r + 1),
        (2 : ℝ) ^ q * (A l * B (r - l)) := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.sum_le_sum
      intro l _
      have hc : (r.choose l : ℝ) ≤ (2 : ℝ) ^ q := by
        have hcr : (r.choose l : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.choose_le_two_pow r l
        exact hcr.trans (pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.mp hr; omega))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc (mul_nonneg (hA l) (hB (r - l)))
    _ = (2 : ℝ) ^ q * (∑ r ∈ Finset.range (q + 1), ∑ l ∈ Finset.range (r + 1),
        A l * B (r - l)) := by simp only [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ q * ((∑ l ∈ Finset.range (q + 1), A l) *
        (∑ j ∈ Finset.range (q + 1), B j)) :=
      mul_le_mul_of_nonneg_left (triangle_sum_le_product q A B hA hB) (by positivity)
    _ = _ := by ring

theorem blockNorm_add_le {s q n : ℕ} {f g : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f)
    (K : EulerSpatialSobolevInverse.SpatialJet period directions s g) :
    blockNorm period (J.add K) q n ≤ blockNorm period J q n + blockNorm period K q n := by
  unfold blockNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun r _ => levelNorm_add_le J K)

/-- Multiplication is bounded at the fixed base Sobolev order q. -/
theorem multiply_base_block_bound {s q : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f) (h : q ≤ s) :
    blockNorm period (EulerSpatialSobolevInverse.SpatialJet.multiply K J) q 0 ≤
      coefficientBlock period K q 0 * blockNorm period J q 0 := by
  unfold blockNorm coefficientBlock
  simp only [Nat.zero_add]
  calc
    _ ≤ ∑ r ∈ Finset.range (q + 1), leibnizConvolution (boundLevel period K) (levelNorm period J) r :=
      Finset.sum_le_sum (fun r hr => multiply_levelNorm_le K J (by have := Finset.mem_range.mp hr; omega))
    _ ≤ _ := base_convolution_bound q (boundLevel period K) (levelNorm period J)
      (fun _ => boundLevel_nonneg K) (fun _ => levelNorm_nonneg J)

/-- Leibniz in external derivative order, with all fixed Sobolev derivatives inside the blocks. -/
theorem multiply_blockNorm_bound {s q n : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f) (h : n + q ≤ s) :
    blockNorm period (EulerSpatialSobolevInverse.SpatialJet.multiply K J) q n ≤
      leibnizConvolution (coefficientBlock period K q) (blockNorm period J q) n := by
  induction n generalizing s A f with
  | zero =>
    simpa [leibnizConvolution] using multiply_base_block_bound K J (by omega : q ≤ s)
  | succ n ih =>
    cases s with
    | zero => omega
    | succ s =>
      cases K with
      | succ dA lowerA hA =>
        cases J with
        | succ df lowerF hF =>
          let K := EulerSpatialSobolevInverse.CoefficientJet.succ dA lowerA hA
          let J := EulerSpatialSobolevInverse.SpatialJet.succ (f := f) df lowerF hF
          have ht : ∀ i,
              blockNorm period ((EulerSpatialSobolevInverse.SpatialJet.multiply K.truncate (lowerF i)).add
                (EulerSpatialSobolevInverse.SpatialJet.multiply (lowerA i) J.truncate)) q n ≤
              leibnizConvolution (coefficientBlock period K q) (blockNorm period (lowerF i) q) n +
                leibnizConvolution (coefficientBlock period (lowerA i) q) (blockNorm period J q) n := by
            intro i
            have hleft := ih K.truncate (lowerF i) (by omega : n + q ≤ s)
            have hright := ih (lowerA i) J.truncate (by omega : n + q ≤ s)
            have heqL : leibnizConvolution (coefficientBlock period K.truncate q)
                (blockNorm period (lowerF i) q) n =
                leibnizConvolution (coefficientBlock period K q) (blockNorm period (lowerF i) q) n :=
              leibnizConvolution_congr _ _ _ _ n
                (fun l hl => coefficientBlock_truncate K (by omega)) (fun _ _ => rfl)
            have heqR : leibnizConvolution (coefficientBlock period (lowerA i) q)
                (blockNorm period J.truncate q) n =
                leibnizConvolution (coefficientBlock period (lowerA i) q) (blockNorm period J q) n :=
              leibnizConvolution_congr _ _ _ _ n
                (fun _ _ => rfl) (fun l hl => blockNorm_truncate J (by omega))
            rw [heqL] at hleft
            rw [heqR] at hright
            exact (blockNorm_add_le _ _).trans (add_le_add hleft hright)
          rw [EulerSpatialSobolevInverse.SpatialJet.multiply, blockNorm_succ]
          calc
            _ ≤ ∑ i, (leibnizConvolution (coefficientBlock period K q) (blockNorm period (lowerF i) q) n +
                leibnizConvolution (coefficientBlock period (lowerA i) q) (blockNorm period J q) n) :=
              Finset.sum_le_sum (fun i _ => ht i)
            _ = leibnizConvolution (coefficientBlock period K q)
                  (fun l => ∑ i, blockNorm period (lowerF i) q l) n +
                leibnizConvolution (fun l => ∑ i, coefficientBlock period (lowerA i) q l)
                  (blockNorm period J q) n := by
              rw [Finset.sum_add_distrib, sum_leibnizConvolution_right, sum_leibnizConvolution_left]
            _ = leibnizConvolution (coefficientBlock period K q) (blockNorm period J q) (n + 1) := by
              rw [leibnizConvolution_succ]
              congr 2
              · funext l; exact (blockNorm_succ J q l).symm
              · funext l; exact (coefficientBlock_succ dA lowerA hA q l).symm

end EulerH6Pressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! Positive external-order commutators in actual fixed-order Sobolev blocks. -/

noncomputable section

namespace EulerH6Pressure

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerJetProductBounds EulerPressureJetIdentities EulerPressureSpatialRegularity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)] {directions : Fin 4 → LiftTangent}

/-- The zero field has a genuine strong Sobolev jet at every finite order. -/
def zeroJet : (q : ℕ) → EulerSpatialSobolevInverse.SpatialJet period directions q (0 : LiftL2 period)
  | 0 => .zero 0
  | q + 1 => .succ (fun _ => 0) (fun _ => zeroJet q) (fun _ => by
      simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (0 : LiftL2 period))

theorem zeroJet_norm (q : ℕ) : (zeroJet period (directions := directions) q).sobolevNorm = 0 := by
  induction q with
  | zero => simp [zeroJet, EulerSpatialSobolevInverse.SpatialJet.sobolevNorm]
  | succ q ih => simp [zeroJet, EulerSpatialSobolevInverse.SpatialJet.sobolevNorm, ih]

@[simp]
theorem sobolevSize_zero (q : ℕ) : sobolevSize period (directions := directions) q 0 = 0 := by
  rw [sobolevSize_eq period (zeroJet period q), zeroJet_norm]

variable {period}

/-- An actual base-order Sobolev jet for the external product commutator. -/
def commutatorJet {s q n : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f)
    (w : Fin n → Fin 4) (h : n + q ≤ s) :
    EulerSpatialSobolevInverse.SpatialJet period directions q
      ((EulerSpatialSobolevInverse.SpatialJet.multiply K J).word w - A.operator (J.word w)) :=
  (SpatialJet.derivativeJet (EulerSpatialSobolevInverse.SpatialJet.multiply K J) w h).sub
    (EulerSpatialSobolevInverse.SpatialJet.multiply (CoefficientJet.restrict K q (by omega))
      (SpatialJet.derivativeJet J w h))

/-- Sum of the actual base Sobolev norms of the external product commutators. -/
def commutatorBlock {s : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f) (q n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin 4, sobolevSize period (directions := directions) q
    ((EulerSpatialSobolevInverse.SpatialJet.multiply K J).word w - A.operator (J.word w))

theorem commutatorBlock_zero {s q : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f) : commutatorBlock K J q 0 = 0 := by
  simp [commutatorBlock]

theorem commutatorBlock_nonneg {s q n : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f) : 0 ≤ commutatorBlock K J q n :=
  Finset.sum_nonneg (fun _ _ => sobolevSize_nonneg _ _)

/-- Truncation preserves every valid external commutator as an actual L² field. -/
theorem commutatorBlock_truncate {s q n : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions (s + 1) A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions (s + 1) f) (h : n ≤ s) :
    commutatorBlock K.truncate J.truncate q n = commutatorBlock K J q n := by
  unfold commutatorBlock
  apply Finset.sum_congr rfl
  intro w _
  rw [EulerPressureJetIdentities.SpatialJet.word_unique
    (EulerSpatialSobolevInverse.SpatialJet.multiply K.truncate J.truncate)
    (EulerSpatialSobolevInverse.SpatialJet.multiply K J) rfl h (by omega) w,
    EulerPressureJetIdentities.SpatialJet.word_unique J.truncate J rfl h (by omega) w]

/-- The external commutator recurrence uses a fixed Sobolev norm at every leaf. -/
theorem commutatorBlock_succ_le {s q n : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions (s + 1) A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions (s + 1) f) (h : n + q ≤ s) :
    commutatorBlock K J q (n + 1) ≤
      match K, J with
      | .succ _ lowerA _, .succ _ lowerF _ =>
          ∑ i, (commutatorBlock K.truncate (lowerF i) q n +
            blockNorm period (EulerSpatialSobolevInverse.SpatialJet.multiply (lowerA i) J.truncate) q n) := by
  cases K with
  | succ dA lowerA hA =>
    cases J with
    | succ df lowerF hF =>
      let K := EulerSpatialSobolevInverse.CoefficientJet.succ dA lowerA hA
      let J := EulerSpatialSobolevInverse.SpatialJet.succ df lowerF hF
      rw [commutatorBlock, sum_word_snoc]
      apply Finset.sum_le_sum
      intro i _
      rw [commutatorBlock, blockNorm_eq_word_sizes _ h, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro w _
      rw [multiply_word_snoc]
      simp only [EulerSpatialSobolevInverse.SpatialJet.word_succ, Fin.init_snoc]
      have hlast : (Fin.snoc (α := fun _ : Fin (n + 1) => Fin 4) w i) (Fin.last n) = i := by
        simp [Fin.snoc]
      rw [hlast]
      have he :
          (EulerSpatialSobolevInverse.SpatialJet.multiply K.truncate (lowerF i)).word w +
            (EulerSpatialSobolevInverse.SpatialJet.multiply (lowerA i) J.truncate).word w -
            A.operator ((lowerF i).word w) =
          ((EulerSpatialSobolevInverse.SpatialJet.multiply K.truncate (lowerF i)).word w -
            A.operator ((lowerF i).word w)) +
            (EulerSpatialSobolevInverse.SpatialJet.multiply (lowerA i) J.truncate).word w := by abel
      rw [he]
      exact sobolevSize_add_le
        (commutatorJet K.truncate (lowerF i) w h)
        (SpatialJet.derivativeJet (EulerSpatialSobolevInverse.SpatialJet.multiply (lowerA i) J.truncate) w h)

/-- The complete external commutator estimate has only positive coefficient derivative orders. -/
theorem commutatorBlock_bound {s q n : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f) (h : n + q ≤ s) :
    commutatorBlock K J q n ≤
      commutatorConvolution (coefficientBlock period K q) (blockNorm period J q) n := by
  induction n generalizing s A f with
  | zero => simp [commutatorConvolution_eq_sum, commutatorBlock_zero]
  | succ n ih =>
    cases s with
    | zero => omega
    | succ s =>
      cases K with
      | succ dA lowerA hA =>
        cases J with
        | succ df lowerF hF =>
          let K := EulerSpatialSobolevInverse.CoefficientJet.succ dA lowerA hA
          let J := EulerSpatialSobolevInverse.SpatialJet.succ df lowerF hF
          have ht : ∀ i,
              commutatorBlock K.truncate (lowerF i) q n +
                blockNorm period (EulerSpatialSobolevInverse.SpatialJet.multiply (lowerA i) J.truncate) q n ≤
              commutatorConvolution (coefficientBlock period K q) (blockNorm period (lowerF i) q) n +
                leibnizConvolution (coefficientBlock period (lowerA i) q) (blockNorm period J q) n := by
            intro i
            have hleft := ih K.truncate (lowerF i) (by omega : n + q ≤ s)
            have hright := multiply_blockNorm_bound (lowerA i) J.truncate (by omega : n + q ≤ s)
            have heqL : commutatorConvolution (coefficientBlock period K.truncate q)
                (blockNorm period (lowerF i) q) n =
                commutatorConvolution (coefficientBlock period K q) (blockNorm period (lowerF i) q) n :=
              commutatorConvolution_congr _ _ _ _ n
                (fun l hl => coefficientBlock_truncate K (by omega)) (fun _ _ => rfl)
            have heqR : leibnizConvolution (coefficientBlock period (lowerA i) q)
                (blockNorm period J.truncate q) n =
                leibnizConvolution (coefficientBlock period (lowerA i) q) (blockNorm period J q) n :=
              leibnizConvolution_congr _ _ _ _ n
                (fun _ _ => rfl) (fun l hl => blockNorm_truncate J (by omega))
            rw [heqL] at hleft
            rw [heqR] at hright
            exact add_le_add hleft hright
          calc
            _ ≤ ∑ i, (commutatorBlock K.truncate (lowerF i) q n +
                blockNorm period (EulerSpatialSobolevInverse.SpatialJet.multiply (lowerA i) J.truncate) q n) :=
              commutatorBlock_succ_le K J (by omega)
            _ ≤ ∑ i, (commutatorConvolution (coefficientBlock period K q)
                  (blockNorm period (lowerF i) q) n +
                leibnizConvolution (coefficientBlock period (lowerA i) q) (blockNorm period J q) n) :=
              Finset.sum_le_sum (fun i _ => ht i)
            _ = commutatorConvolution (coefficientBlock period K q)
                  (fun l => ∑ i, blockNorm period (lowerF i) q l) n +
                leibnizConvolution (fun l => ∑ i, coefficientBlock period (lowerA i) q l)
                  (blockNorm period J q) n := by
              rw [Finset.sum_add_distrib, sum_commutatorConvolution_right, sum_leibnizConvolution_left]
            _ = commutatorConvolution (coefficientBlock period K q) (blockNorm period J q) (n + 1) := by
              rw [commutatorConvolution_succ]
              congr 2
              · funext l; exact (blockNorm_succ J q l).symm
              · funext l; exact (coefficientBlock_succ dA lowerA hA q l).symm

end EulerH6Pressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual coercive pressure inverse in fixed Sobolev blocks, followed by external Gevrey weighting. -/

noncomputable section

namespace EulerH6Pressure

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerJetProductBounds EulerPressureJetIdentities EulerPressureSpatialRegularity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)] {directions : Fin 4 → LiftTangent}

/-- The already-constructed coercive inverse is bounded in the genuine fixed-order Sobolev norm. -/
theorem pressure_sobolevSize_bound {q : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions q A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions q f)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) :
    sobolevSize period (directions := directions) q (A.pressure κ m c hc hpos f) ≤
      K.pressureConstant c * sobolevSize period (directions := directions) q f := by
  rw [sobolevSize_eq period (J.solvePressure K κ m c hc hpos), sobolevSize_eq period J]
  exact J.solvePressure_norm_le K κ m c hc hpos

variable {period}

/-- Apply the fixed-order Sobolev inverse separately to every actual external derivative word. -/
theorem pressure_block_inverse {s q n : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (hq : q ≤ s) (h : n + q ≤ s) :
    blockNorm period (J.solvePressure K κ m c hc hpos) q n ≤
      (CoefficientJet.restrict K q hq).pressureConstant c *
        (blockNorm period J q n + commutatorBlock K (J.solvePressure K κ m c hc hpos) q n) := by
  let P := J.solvePressure K κ m c hc hpos
  let K₀ := CoefficientJet.restrict K q hq
  have hw : ∀ w : Fin n → Fin 4,
      sobolevSize period (directions := directions) q (P.word w) ≤
        K₀.pressureConstant c * (sobolevSize period (directions := directions) q (J.word w) +
          sobolevSize period (directions := directions) q
            ((EulerSpatialSobolevInverse.SpatialJet.multiply K P).word w - A.operator (P.word w))) := by
    intro w
    let R := J.word w -
      ((EulerSpatialSobolevInverse.SpatialJet.multiply K P).word w - A.operator (P.word w))
    let RJ := (SpatialJet.derivativeJet J w h).sub (commutatorJet K P w h)
    have hi : P.word w = A.pressure κ m c hc hpos R :=
      EulerPressureJetIdentities.SpatialJet.pressure_word_inverse K J κ m c hc hpos (by omega) w
    calc
      _ = sobolevSize period (directions := directions) q (A.pressure κ m c hc hpos R) :=
        congrArg (sobolevSize period (directions := directions) q) hi
      _ ≤ K₀.pressureConstant c * sobolevSize period (directions := directions) q R :=
        pressure_sobolevSize_bound period K₀ RJ κ m c hc hpos
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sobolevSize_sub_le (SpatialJet.derivativeJet J w h) (commutatorJet K P w h))
        (K₀.pressureConstant_nonneg c hc)
  calc
    _ = ∑ w : Fin n → Fin 4, sobolevSize period (directions := directions) q (P.word w) :=
      blockNorm_eq_word_sizes P h
    _ ≤ ∑ w : Fin n → Fin 4, K₀.pressureConstant c *
        (sobolevSize period (directions := directions) q (J.word w) +
          sobolevSize period (directions := directions) q
            ((EulerSpatialSobolevInverse.SpatialJet.multiply K P).word w - A.operator (P.word w))) :=
      Finset.sum_le_sum (fun w _ => hw w)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← blockNorm_eq_word_sizes J h]
      rfl

/-- The pressure recurrence has the required external-order binomial coefficients and Hq blocks. -/
theorem pressure_block_recurrence {s q n : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (hq : q ≤ s) (h : n + q ≤ s) (M : ℝ)
    (hM : (CoefficientJet.restrict K q hq).pressureConstant c ≤ M) :
    blockNorm period (J.solvePressure K κ m c hc hpos) q n ≤
      M * (blockNorm period J q n + ∑ l ∈ Finset.range n,
        (n.choose (l + 1) : ℝ) * coefficientBlock period K q (l + 1) *
          blockNorm period (J.solvePressure K κ m c hc hpos) q (n - (l + 1))) := by
  let P := J.solvePressure K κ m c hc hpos
  let K₀ := CoefficientJet.restrict K q hq
  have hsum : 0 ≤ ∑ l ∈ Finset.range n,
      (n.choose (l + 1) : ℝ) * coefficientBlock period K q (l + 1) *
        blockNorm period P q (n - (l + 1)) := by
    apply Finset.sum_nonneg
    intro l _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (coefficientBlock_nonneg K)) (blockNorm_nonneg P)
  calc
    _ ≤ K₀.pressureConstant c * (blockNorm period J q n + commutatorBlock K P q n) :=
      pressure_block_inverse K J κ m c hc hpos hq h
    _ ≤ K₀.pressureConstant c * (blockNorm period J q n +
        commutatorConvolution (coefficientBlock period K q) (blockNorm period P q) n) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (commutatorBlock_bound K P h) _)
        (K₀.pressureConstant_nonneg c hc)
    _ = K₀.pressureConstant c * (blockNorm period J q n + ∑ l ∈ Finset.range n,
        (n.choose (l + 1) : ℝ) * coefficientBlock period K q (l + 1) *
          blockNorm period P q (n - (l + 1))) := by rw [commutatorConvolution_eq_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right hM (add_nonneg (blockNorm_nonneg J) hsum)

/-- Source equation18's shifted inverse estimate in genuine fixed Hq blocks.
The constant depends on q and base coefficient bounds, and is independent of the external cutoff N. -/
theorem pressure_shifted_Hq_bound {s q : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (N : ℕ) (hN : N + q ≤ s) (hq : q ≤ s)
    (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (CoefficientJet.restrict K q hq).pressureConstant c ≤ M)
    (hsmall : 4 * M * (ρ * Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N →
      coefficientBlock period K q l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2) :
    (∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) * EulerPacketWeights.weight ρ (n + 1) *
      blockNorm period (J.solvePressure K κ m c hc hpos) q n) ≤
      2 * M * ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) * EulerPacketWeights.weight ρ (n + 1) *
        blockNorm period J q n := by
  apply EulerWeightedPressure.shifted_weighted_inverse ρ Rc M hρ hRc hM hsmall N
    (coefficientBlock period K q) (blockNorm period J q)
    (blockNorm period (J.solvePressure K κ m c hc hpos) q)
    (fun _ => blockNorm_nonneg J) (fun _ => blockNorm_nonneg _) hcoeff
  intro n hn
  exact pressure_block_recurrence K J κ m c hc hpos hq (by omega) M hbase

end EulerH6Pressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! Explicit polynomial dependence of the fixed-order inverse on coefficient bounds. -/

noncomputable section

namespace EulerH6Pressure

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerJetProductBounds EulerPressureJetIdentities EulerPressureSpatialRegularity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)] {directions : Fin 4 → LiftTangent}

omit [Fact (0 < period)] in
theorem coefficient_restrict_level {s q n : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (hq : q ≤ s) (hn : n ≤ q) :
    boundLevel period (CoefficientJet.restrict K q hq) n = boundLevel period K n := by
  induction q generalizing s A n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst n
    simp [CoefficientJet.restrict, boundLevel]
  | succ q ih =>
    cases s with
    | zero => omega
    | succ s =>
      cases K with
      | succ dA lower hd =>
        cases n with
        | zero => simp only [CoefficientJet.restrict, boundLevel]
        | succ n =>
          simp only [CoefficientJet.restrict, boundLevel]
          exact Finset.sum_congr rfl (fun i _ => ih (lower i) (by omega) (by omega))

variable {period}

omit [Fact (0 < period)] in
/-- Uniform coefficient level bounds pass to every immediate derivative subtree. -/
theorem coefficient_child_levels {s : ℕ} {A : SmoothCoefficient period}
    (dA : Fin 4 → SmoothCoefficient period)
    (lower : ∀ i, EulerSpatialSobolevInverse.CoefficientJet period directions s (dA i))
    (hd : ∀ i x, (dA i).coefficient x = EulerTransportDerivatives.fieldDerivative period (directions i) A.coefficient x)
    (L : ℝ)
    (h : ∀ r ≤ s + 1, boundLevel period (.succ dA lower hd) r ≤ L) (i : Fin 4) :
    ∀ r ≤ s, boundLevel period (lower i) r ≤ L := by
  intro r hr
  have hs := h (r + 1) (by omega)
  rw [boundLevel] at hs
  exact (Finset.single_le_sum (fun j _ => boundLevel_nonneg (lower j)) (Finset.mem_univ i)).trans hs

omit [Fact (0 < period)] in
/-- The fixed-order multiplier constant has an explicit polynomial bound. -/
theorem productConstant_polynomial {q : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions q A)
    (L : ℝ) (hL : 0 ≤ L) (hcoeff : ∀ r ≤ q, boundLevel period K r ≤ L) :
    K.productConstant ≤ (9 : ℝ) ^ q * L := by
  induction q generalizing A with
  | zero =>
    cases K
    simpa [EulerSpatialSobolevInverse.CoefficientJet.productConstant, boundLevel] using hcoeff 0 (by omega)
  | succ q ih =>
    cases K with
    | succ dA lower hd =>
      let K := EulerSpatialSobolevInverse.CoefficientJet.succ dA lower hd
      have ht : ∀ r ≤ q, boundLevel period K.truncate r ≤ L := by
        intro r hr
        rw [boundLevel_truncate K hr]
        exact hcoeff r (by omega)
      have hbase := ih K.truncate ht
      have hchild : ∀ i, (lower i).productConstant ≤ (9 : ℝ) ^ q * L :=
        fun i => ih (lower i) (coefficient_child_levels dA lower hd L hcoeff i)
      have hzero : (A.bound : ℝ) ≤ L := by simpa only [boundLevel] using hcoeff 0 (by omega)
      have hpower : L ≤ (9 : ℝ) ^ q * L := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9)) hL
      calc
        _ = (A.bound : ℝ) + ∑ i : Fin 4,
            (K.truncate.productConstant + (lower i).productConstant) := by
          rw [EulerSpatialSobolevInverse.CoefficientJet.productConstant]
        _ ≤ L + ∑ _i : Fin 4, ((9 : ℝ) ^ q * L + (9 : ℝ) ^ q * L) :=
          add_le_add hzero (Finset.sum_le_sum (fun i _ => add_le_add hbase (hchild i)))
        _ = L + 8 * ((9 : ℝ) ^ q * L) := by simp; ring
        _ ≤ (9 : ℝ) ^ (q + 1) * L := by rw [pow_succ]; nlinarith only [hpower]

/-- A simple bound used to keep the inverse majorant polynomial at each fixed order. -/
theorem succ_le_three_pow (q : ℕ) : q + 1 ≤ 3 ^ q := by
  induction q with
  | zero => norm_num
  | succ q ih => rw [pow_succ]; omega

/-- The inverse majorant dominates nine times the fixed-order multiplier majorant. -/
theorem inverse_majorant_dominates (q : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    9 * ((9 : ℝ) ^ q * L) ≤ (9 * L) ^ (3 ^ q) := by
  have hp : 1 ≤ L ^ q := one_le_pow₀ hL
  have hstep : L ≤ L ^ (q + 1) := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ L)
  calc
    _ = (9 : ℝ) ^ (q + 1) * L := by rw [pow_succ]; ring
    _ ≤ (9 : ℝ) ^ (q + 1) * L ^ (q + 1) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (9 * L) ^ (q + 1) := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (succ_le_three_pow q)

/-- One stage of the explicit polynomial inverse bound. -/
theorem inverse_majorant_step {L B M : ℝ} (hL : 1 ≤ L) (hB : L ≤ B) (hM : 9 * B ≤ M) :
    L + 4 * (M * (1 + B * M)) ≤ M ^ 3 := by
  have hM9 : 9 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hLleM : L ≤ M := by linarith
  have hM2 : 81 ≤ M ^ 2 := by nlinarith only [hM9]
  have hcube := mul_le_mul_of_nonneg_right hM2 hM0
  have hprod := mul_le_mul_of_nonneg_right hM (sq_nonneg M)
  have hcubepos : 0 ≤ M ^ 3 := by positivity
  nlinarith only [hLleM, hcube, hprod, hcubepos]

omit [Fact (0 < period)] in
/-- Every fixed-order coercive inverse constant is bounded by an explicit polynomial in L.
At the source's Sobolev index6 the exponent is729, independent of the external cutoff. -/
theorem pressureConstant_polynomial {q : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions q A)
    (c L : ℝ) (hc : 0 < c) (hL : 1 ≤ L) (hcL : c⁻¹ ≤ L)
    (hcoeff : ∀ r ≤ q, boundLevel period K r ≤ L) :
    K.pressureConstant c ≤ (9 * L) ^ (3 ^ q) := by
  induction q generalizing A with
  | zero =>
    cases K
    simp only [EulerSpatialSobolevInverse.CoefficientJet.pressureConstant, pow_zero, pow_one]
    linarith
  | succ q ih =>
    cases K with
    | succ dA lower hd =>
      let K := EulerSpatialSobolevInverse.CoefficientJet.succ dA lower hd
      let B : ℝ := (9 : ℝ) ^ q * L
      let M : ℝ := (9 * L) ^ (3 ^ q)
      have ht : ∀ r ≤ q, boundLevel period K.truncate r ≤ L := by
        intro r hr
        rw [boundLevel_truncate K hr]
        exact hcoeff r (by omega)
      have hbase : K.truncate.pressureConstant c ≤ M := ih K.truncate ht
      have hchild : ∀ i, (lower i).productConstant ≤ B :=
        fun i => productConstant_polynomial (lower i) L (by linarith)
          (coefficient_child_levels dA lower hd L hcoeff i)
      have hB : L ≤ B := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9)) (by linarith : 0 ≤ L)
      have hM : 9 * B ≤ M := inverse_majorant_dominates q hL
      have hM0 : 0 ≤ M := by dsimp [M]; positivity
      have hbase0 : 0 ≤ K.truncate.pressureConstant c := K.truncate.pressureConstant_nonneg c hc
      have hB0 : 0 ≤ B := by linarith
      have hterm : ∀ i, K.truncate.pressureConstant c *
          (1 + (lower i).productConstant * K.truncate.pressureConstant c) ≤ M * (1 + B * M) := by
        intro i
        exact mul_le_mul hbase
          (add_le_add le_rfl (mul_le_mul (hchild i) hbase hbase0 hB0))
          (add_nonneg zero_le_one (mul_nonneg (lower i).productConstant_nonneg hbase0)) hM0
      calc
        _ = c⁻¹ + ∑ i : Fin 4, K.truncate.pressureConstant c *
            (1 + (lower i).productConstant * K.truncate.pressureConstant c) := by
          rw [EulerSpatialSobolevInverse.CoefficientJet.pressureConstant]
        _ ≤ L + ∑ _i : Fin 4, M * (1 + B * M) :=
          add_le_add hcL (Finset.sum_le_sum (fun i _ => hterm i))
        _ = L + 4 * (M * (1 + B * M)) := by simp
        _ ≤ M ^ 3 := inverse_majorant_step hL hB hM
        _ = (9 * L) ^ (3 ^ (q + 1)) := by dsimp [M]; rw [← pow_mul, pow_succ]

/-- The shifted Hq pressure estimate with an explicit polynomial coefficient constant.
All assumptions concern the actual coefficient, its derivative bounds, and coercivity. -/
theorem pressure_shifted_Hq_polynomial_bound {s q : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (N : ℕ) (hN : N + q ≤ s) (L ρ Rc : ℝ)
    (hL : 1 ≤ L) (hcL : c⁻¹ ≤ L) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (hbasecoeff : ∀ r ≤ q, boundLevel period K r ≤ L)
    (hsmall : 4 * (9 * L) ^ (3 ^ q) * (ρ * Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N →
      coefficientBlock period K q l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2) :
    (∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) * EulerPacketWeights.weight ρ (n + 1) *
      blockNorm period (J.solvePressure K κ m c hc hpos) q n) ≤
      2 * (9 * L) ^ (3 ^ q) * ∑ n ∈ Finset.range (N + 1),
        ((n + 1 : ℕ) : ℝ) * EulerPacketWeights.weight ρ (n + 1) * blockNorm period J q n := by
  have hq : q ≤ s := by omega
  have hbase : (CoefficientJet.restrict K q hq).pressureConstant c ≤ (9 * L) ^ (3 ^ q) := by
    apply pressureConstant_polynomial _ c L hc hL hcL
    intro r hr
    rw [coefficient_restrict_level period K hq hr]
    exact hbasecoeff r hr
  exact pressure_shifted_Hq_bound K J κ m c hc hpos N hN hq ρ Rc ((9 * L) ^ (3 ^ q))
    hρ hRc (one_le_pow₀ (by linarith)) hbase hsmall hcoeff

end EulerH6Pressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! Fixed H⁶ algebra estimates at every external derivative order, for actual nonlinear fields. -/

noncomputable section

namespace EulerH6Nonlinear

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerCylinderAlgebra
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives EulerVectorCylinder
  EulerJetProductBounds EulerSpatialSobolevInverse
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

section FieldCalculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Fact (0 < period)] in
theorem fieldDerivative_add (a : LiftTangent) (f g : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    fieldDerivative period a (f + g) = fieldDerivative period a f + fieldDerivative period a g := by
  funext x
  have h := (((hf x).differentiable (by simp)) 0).hasFDerivAt.add
    (((hg x).differentiable (by simp)) 0).hasFDerivAt
  exact congrArg (fun A : LiftTangent →L[ℝ] F => A a) h.fderiv

omit [Fact (0 < period)] in
theorem word_add {n : ℕ} (w : Fin n → Fin 4) (f g : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    iteratedFieldDerivative period w (f + g) =
      iteratedFieldDerivative period w f + iteratedFieldDerivative period w g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedFieldDerivative_succ, ih (Fin.tail w), fieldDerivative_add period _ _ _
      (iteratedFieldDerivative_smooth period _ f hf) (iteratedFieldDerivative_smooth period _ g hg)]
    rfl

omit [Fact (0 < period)] in
theorem word_init_last {n : ℕ} (w : Fin (n + 1) → Fin 4) (f : LiftDomain period → F) :
    iteratedFieldDerivative period w f = iteratedFieldDerivative period (Fin.init w)
      (fieldDerivative period (standardDirection (w (Fin.last n))) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fieldDerivative period (standardDirection (w 0))
      (iteratedFieldDerivative period (Fin.tail w) f) =
      fieldDerivative period (standardDirection (w 0))
        (iteratedFieldDerivative period (Fin.tail (Fin.init w))
          (fieldDerivative period (standardDirection (w (Fin.last (n+1)))) f))
    rw [ih (Fin.tail w)]
    rfl

theorem derivative_all_memLp (f : LiftDomain period → F)
    (hfL2 : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (i : Fin 4) :
    ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) f))
        2 (liftMeasure period) := by
  intro j w
  let v : Fin 1 → Fin 4 := fun _ => i
  have h := word_memLp period (show 1+j ≤ 1+j by omega) w v f
    (fun r _ z => hfL2 r z)
  exact h

theorem word_all_memLp {n : ℕ} (w : Fin n → Fin 4) (f : LiftDomain period → F)
    (hfL2 : ∀ j, ∀ v : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period)) :
    ∀ j, ∀ v : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period v (iteratedFieldDerivative period w f))
        2 (liftMeasure period) := by
  intro j v
  exact word_memLp period (show n+j ≤ n+j by omega) v w f (fun r _ z => hfL2 r z)

theorem sobolev_add_le (q : ℕ) (f g : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ q, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ q, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    liftSobolevNorm period q (f + g) ≤ liftSobolevNorm period q f + liftSobolevNorm period q g := by
  unfold liftSobolevNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  rw [word_add period w f g hf hg]
  have hfj := hfL2 j (by have := Finset.mem_range.1 hj; omega) w
  have hgj := hgL2 j (by have := Finset.mem_range.1 hj; omega) w
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfj.eLpNorm_ne_top, hgj.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hfj.1 hgj.1 (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  simpa only [ENNReal.toReal_add hfj.eLpNorm_ne_top hgj.eLpNorm_ne_top] using he

/-- Sum of actual Hq norms of all external derivative words of exactly order n. -/
def wordSobolevNorm (q n : ℕ) (f : LiftDomain period → F) : ℝ :=
  ∑ w : Fin n → Fin 4, liftSobolevNorm period q (iteratedFieldDerivative period w f)

theorem wordSobolevNorm_nonneg (q n : ℕ) (f : LiftDomain period → F) :
    0 ≤ wordSobolevNorm period q n f :=
  Finset.sum_nonneg (fun _ _ => liftSobolevNorm_nonneg period q _)

@[simp] theorem wordSobolevNorm_zero (q : ℕ) (f : LiftDomain period → F) :
    wordSobolevNorm period q 0 f = liftSobolevNorm period q f := by simp [wordSobolevNorm]

theorem wordSobolevNorm_succ (q n : ℕ) (f : LiftDomain period → F) :
    wordSobolevNorm period q (n + 1) f =
      ∑ i : Fin 4, wordSobolevNorm period q n (fieldDerivative period (standardDirection i) f) := by
  unfold wordSobolevNorm
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (EulerSpatialSobolevInverse.SpatialJet.wordSnocEquiv n)
    (fun w => liftSobolevNorm period q (iteratedFieldDerivative period w f))
    (fun v => liftSobolevNorm period q (iteratedFieldDerivative period v.2
      (fieldDerivative period (standardDirection v.1) f)))
    (fun w => by
      change liftSobolevNorm period q (iteratedFieldDerivative period w f) =
        liftSobolevNorm period q (iteratedFieldDerivative period (Fin.init w)
          (fieldDerivative period (standardDirection (w (Fin.last n))) f))
      rw [word_init_last period w f])

theorem wordSobolevNorm_add_le (q n : ℕ) (f g : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    wordSobolevNorm period q n (f + g) ≤ wordSobolevNorm period q n f + wordSobolevNorm period q n g := by
  unfold wordSobolevNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  rw [word_add period w f g hf hg]
  exact sobolev_add_le period q _ _ (iteratedFieldDerivative_smooth period w f hf)
    (iteratedFieldDerivative_smooth period w g hg)
    (fun j _ v => word_all_memLp period w f hfL2 j v)
    (fun j _ v => word_all_memLp period w g hgL2 j v)

end FieldCalculus

omit [Fact (0 < period)] in
theorem fieldDerivative_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : LiftTangent) (f : LiftDomain period → ℝ) (g : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    fieldDerivative period a (fun x => f x • g x) =
      (fun x => fieldDerivative period a f x • g x) + (fun x => f x • fieldDerivative period a g x) := by
  funext x
  have h := (((hf x).differentiable (by simp)) 0).hasFDerivAt.smul
    (((hg x).differentiable (by simp)) 0).hasFDerivAt
  have he := congrArg (fun A : LiftTangent →L[ℝ] F => A a) h.fderiv
  change fderiv ℝ (localFieldLift period f x • localFieldLift period g x) 0 a = _
  simpa [fieldDerivative, localFieldLift, add_comm] using he

/-- All actual derivative words of a smooth H-infinity scalar-vector product lie in L². -/
theorem product_all_memLp (q : ℕ) (f : LiftDomain period → ℝ) (g : LiftDomain period → Domain q)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (fun x => f x • g x)) 2 (liftMeasure period) := by
  intro j
  induction j generalizing f g with
  | zero =>
    intro w
    apply MemLp.of_eval_piLp
    intro i
    have h := real_product_word_memLp period (show 0 ≤ 6 by omega) w f (coordinate q i ∘ g)
      hf (postcomp_smooth period _ g hg) (fun r _ v => hfL2 r v)
      (fun r _ v => postcomp_word_memLp period (show r ≤ r by omega) _ g hg (fun a _ z => hgL2 a z) v)
    exact h
  | succ j ih =>
    intro w
    rw [word_init_last period w, fieldDerivative_smul period _ f g hf hg]
    rw [word_add period (Fin.init w)
      (fun x => fieldDerivative period (standardDirection (w (Fin.last j))) f x • g x)
      (fun x => f x • fieldDerivative period (standardDirection (w (Fin.last j))) g x)
      (fun x => (fieldDerivative_smooth period _ f hf x).smul (hg x))
      (fun x => (hf x).smul (fieldDerivative_smooth period _ g hg x))]
    exact (ih _ _ (fieldDerivative_smooth period _ f hf) hg
      (derivative_all_memLp period f hfL2 _) hgL2 (Fin.init w)).add
      (ih _ _ hf (fieldDerivative_smooth period _ g hg) hfL2
        (derivative_all_memLp period g hgL2 _) (Fin.init w))

/-- The H⁶ algebra constant is fixed, independently of the external derivative order. -/
def productConstant (q : ℕ) : ℝ := (q : ℝ) * (5461 * 128 * lowDerivativeConstant period)

theorem productConstant_nonneg (q : ℕ) : 0 ≤ productConstant period q :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (lowDerivativeConstant_nonneg period))

/-- Exact external-order binomial convolution for actual scalar-vector products in fixed H⁶. -/
theorem product_wordSobolevNorm_bound (q n : ℕ)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Domain q)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    wordSobolevNorm period 6 n (fun x => f x • g x) ≤
      productConstant period q * leibnizConvolution
        (fun l => wordSobolevNorm period 6 l f) (fun l => wordSobolevNorm period 6 l g) n := by
  induction n generalizing f g with
  | zero =>
    simpa [leibnizConvolution, productConstant, mul_assoc] using
      cylinder_H6_scalar_vector_product period q f g hf hg (fun j _ w => hfL2 j w) (fun j _ w => hgL2 j w)
  | succ n ih =>
    rw [wordSobolevNorm_succ]
    calc
      _ ≤ ∑ i : Fin 4, productConstant period q *
          (leibnizConvolution
            (fun l => wordSobolevNorm period 6 l (fieldDerivative period (standardDirection i) f))
            (fun l => wordSobolevNorm period 6 l g) n +
           leibnizConvolution
            (fun l => wordSobolevNorm period 6 l f)
            (fun l => wordSobolevNorm period 6 l (fieldDerivative period (standardDirection i) g)) n) := by
        apply Finset.sum_le_sum
        intro i _
        rw [fieldDerivative_smul period _ f g hf hg]
        have hdf := fieldDerivative_smooth period (standardDirection i) f hf
        have hdg := fieldDerivative_smooth period (standardDirection i) g hg
        have hdfL2 := derivative_all_memLp period f hfL2 i
        have hdgL2 := derivative_all_memLp period g hgL2 i
        exact (wordSobolevNorm_add_le period 6 n
          (fun x => fieldDerivative period (standardDirection i) f x • g x)
          (fun x => f x • fieldDerivative period (standardDirection i) g x)
          (fun x => (hdf x).smul (hg x))
          (fun x => (hf x).smul (hdg x))
          (product_all_memLp period q _ g hdf hg hdfL2 hgL2)
          (product_all_memLp period q f _ hf hdg hfL2 hdgL2)).trans
          ((add_le_add (ih _ _ hdf hg hdfL2 hgL2) (ih _ _ hf hdg hfL2 hdgL2)).trans_eq (mul_add ..).symm)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib,
          sum_leibnizConvolution_left, sum_leibnizConvolution_right]
        simp_rw [← wordSobolevNorm_succ]
        rw [leibnizConvolution_succ, add_comm]

end EulerH6Nonlinear
end
end EulerChunkUnit

section EulerChunkUnit

/-! Mixed derivative product estimates with only five total derivatives, for the base transport commutator. -/

noncomputable section

namespace EulerMixedH5Product

open MeasureTheory EulerSobolev EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  EulerCylinderSobolev EulerRealCylinder EulerVectorCylinder EulerGeneralCylinderAlgebra EulerH6Nonlinear
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- An explicit uniform constant for mixed scalar-vector derivative products through total order five. -/
def mixedConstant : ℝ := 3 * 85 * cylinderEmbeddingConstant period

theorem mixedConstant_nonneg : 0 ≤ mixedConstant period := by
  unfold mixedConstant
  exact mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period)

/-- Low scalar derivatives are bounded by the original H⁵ norm. -/
theorem scalar_word_pointwise {k : ℕ} (hk : k ≤ 2) (w : Fin k → Fin 4)
    (f : LiftDomain period → ℝ) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL : ∀ j ≤ 5, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖iteratedFieldDerivative period w f x‖ ≤ mixedConstant period * liftSobolevNorm period 5 f := by
  have h := real_cylinder_pointwise_le_H3 period (iteratedFieldDerivative period w f)
    (iteratedFieldDerivative_smooth period w f hf)
    (fun j hj v => word_memLp period (by omega : k+j ≤ 5) v w f hfL) x
  have h2 := mul_le_mul_of_nonneg_left (word_H3_le_Hq period (by omega : k+3 ≤ 5) w f)
    (cylinderEmbeddingConstant_nonneg period)
  apply h.trans (h2.trans _)
  unfold mixedConstant
  have hpos := mul_nonneg (cylinderEmbeddingConstant_nonneg period) (liftSobolevNorm_nonneg period 5 f)
  nlinarith

/-- Low vector derivatives are bounded by the original H⁵ norm. -/
theorem vector_word_pointwise {k : ℕ} (hk : k ≤ 2) (w : Fin k → Fin 4)
    (f : LiftDomain period → Vector3) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL : ∀ j ≤ 5, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖iteratedFieldDerivative period w f x‖ ≤ mixedConstant period * liftSobolevNorm period 5 f := by
  have h := vector_cylinder_pointwise_le_H3 period 3 (iteratedFieldDerivative period w f)
    (iteratedFieldDerivative_smooth period w f hf)
    (fun j hj v => word_memLp period (by omega : k+j ≤ 5) v w f hfL) x
  have h2 := mul_le_mul_of_nonneg_left (word_H3_le_Hq period (by omega : k+3 ≤ 5) w f)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (cylinderEmbeddingConstant_nonneg period))
  exact h.trans (h2.trans_eq (by unfold mixedConstant; ring))

/-- An actual pointwise L² domination gives both integrability and the corresponding norm estimate. -/
theorem memLp_norm_of_domination {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : LiftDomain period → E) (g : LiftDomain period → F) (c : ℝ) (hc : 0 ≤ c)
    (hf : AEStronglyMeasurable f (liftMeasure period)) (hg : MemLp g 2 (liftMeasure period))
    (h : ∀ᵐ x ∂liftMeasure period, ‖f x‖ ≤ c*‖g x‖) :
    MemLp f 2 (liftMeasure period) ∧
      (eLpNorm f 2 (liftMeasure period)).toReal ≤ c*(eLpNorm g 2 (liftMeasure period)).toReal := by
  have hm := hg.of_le_mul hf h
  refine ⟨hm, ?_⟩
  have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul h (2 : ℝ≥0∞)
  have hfin : ENNReal.ofReal c * eLpNorm g 2 (liftMeasure period) ≠ ⊤ := by finiteness
  have hh' := ENNReal.toReal_mono hfin hh
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using hh'

/-- The literal product of two derivative words with at most five total derivatives is in L² with a fixed H⁵ bound. -/
theorem mixed_product_bound {k l : ℕ} (hkl : k+l ≤ 5)
    (w : Fin k → Fin 4) (v : Fin l → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j ≤ 5, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period))
    (hgL : ∀ j ≤ 5, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2 (liftMeasure period)) :
    MemLp (fun x => iteratedFieldDerivative period w f x • iteratedFieldDerivative period v g x) 2 (liftMeasure period) ∧
    (eLpNorm (fun x => iteratedFieldDerivative period w f x • iteratedFieldDerivative period v g x)
      2 (liftMeasure period)).toReal ≤ mixedConstant period * liftSobolevNorm period 5 f * liftSobolevNorm period 5 g := by
  have hmeas : AEStronglyMeasurable (fun x => iteratedFieldDerivative period w f x • iteratedFieldDerivative period v g x)
      (liftMeasure period) :=
    ((smoothField_continuous period _ (iteratedFieldDerivative_smooth period w f hf)).smul
      (smoothField_continuous period _ (iteratedFieldDerivative_smooth period v g hg))).aestronglyMeasurable
  by_cases hk : k ≤ 2
  · have h := memLp_norm_of_domination period _ (iteratedFieldDerivative period v g)
      (mixedConstant period * liftSobolevNorm period 5 f)
      (mul_nonneg (mixedConstant_nonneg period) (liftSobolevNorm_nonneg period 5 f)) hmeas (hgL l (by omega) v)
      (Filter.Eventually.of_forall (fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (scalar_word_pointwise period hk w f hf hfL x) (norm_nonneg _)))
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (word_L2_le_liftSobolevNorm period (by omega : l ≤ 5) v g)
      (mul_nonneg (mixedConstant_nonneg period) (liftSobolevNorm_nonneg period 5 f)))⟩
  · have hl : l ≤ 2 := by omega
    have h := memLp_norm_of_domination period _ (iteratedFieldDerivative period w f)
      (mixedConstant period * liftSobolevNorm period 5 g)
      (mul_nonneg (mixedConstant_nonneg period) (liftSobolevNorm_nonneg period 5 g)) hmeas (hfL k (by omega) w)
      (Filter.Eventually.of_forall (fun x => by
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (vector_word_pointwise period hl v g hg hgL x) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    refine ⟨h.1, h.2.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (word_L2_le_liftSobolevNorm period (by omega : k ≤ 5) w f)
      (mul_nonneg (mixedConstant_nonneg period) (liftSobolevNorm_nonneg period 5 g))).trans_eq (by ring)

/-- The real L² norm obeys the triangle inequality whenever both actual fields are square-integrable. -/
theorem fieldL2_add_le {E : Type*} [NormedAddCommGroup E]
    (f g : LiftDomain period → E) (hf : MemLp f 2 (liftMeasure period)) (hg : MemLp g 2 (liftMeasure period)) :
    (eLpNorm (f+g) 2 (liftMeasure period)).toReal ≤
      (eLpNorm f 2 (liftMeasure period)).toReal+(eLpNorm g 2 (liftMeasure period)).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hf.1 hg.1 (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  simpa only [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using h

end EulerMixedH5Product
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual outer derivatives of mixed products, with a fixed total derivative budget. -/

noncomputable section

namespace EulerMixedH5Product

open MeasureTheory EulerSobolev EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  EulerCylinderSobolev EulerRealCylinder EulerVectorCylinder EulerGeneralCylinderAlgebra EulerH6Nonlinear
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Outer product differentiation preserves the total derivative budget and costs only the finite Leibniz factor. -/
theorem mixed_outer_product_bound {n k l : ℕ} (hnkl : n+k+l ≤ 5)
    (a : Fin n → Fin 4) (w : Fin k → Fin 4) (v : Fin l → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j ≤ 5, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period))
    (hgL : ∀ j ≤ 5, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period a
      (fun x => iteratedFieldDerivative period w f x • iteratedFieldDerivative period v g x)) 2 (liftMeasure period) ∧
    (eLpNorm (iteratedFieldDerivative period a
      (fun x => iteratedFieldDerivative period w f x • iteratedFieldDerivative period v g x))
      2 (liftMeasure period)).toReal ≤ (2 : ℝ)^n * mixedConstant period * liftSobolevNorm period 5 f * liftSobolevNorm period 5 g := by
  induction n generalizing k l with
  | zero => simpa only [iteratedFieldDerivative_zero, pow_zero, one_mul] using mixed_product_bound period (by omega : k+l ≤ 5) w v f g hf hg hfL hgL
  | succ n ih =>
    let i := a (Fin.last n)
    let F := iteratedFieldDerivative period w f
    let G := iteratedFieldDerivative period v g
    have hF : ∀ x, ContDiff ℝ ∞ (localFieldLift period F x) := iteratedFieldDerivative_smooth period w f hf
    have hG : ∀ x, ContDiff ℝ ∞ (localFieldLift period G x) := iteratedFieldDerivative_smooth period v g hg
    have h1 := ih (by omega : n+(k+1)+l ≤ 5) (Fin.init a) (Fin.cons i w) v
    have h2 := ih (by omega : n+k+(l+1) ≤ 5) (Fin.init a) w (Fin.cons i v)
    have he : iteratedFieldDerivative period a (fun x => F x • G x) =
        iteratedFieldDerivative period (Fin.init a)
          (fun x => iteratedFieldDerivative period (Fin.cons i w) f x • G x) +
        iteratedFieldDerivative period (Fin.init a)
          (fun x => F x • iteratedFieldDerivative period (Fin.cons i v) g x) := by
      rw [word_init_last, fieldDerivative_smul period _ F G hF hG]
      have hleft : ∀ x, ContDiff ℝ ∞ (localFieldLift period
          (fun x => fieldDerivative period (standardDirection i) F x • G x) x) :=
        fun x => (fieldDerivative_smooth period _ F hF x).smul (hG x)
      have hright : ∀ x, ContDiff ℝ ∞ (localFieldLift period
          (fun x => F x • fieldDerivative period (standardDirection i) G x) x) :=
        fun x => (hF x).smul (fieldDerivative_smooth period _ G hG x)
      rw [word_add period (Fin.init a) _ _ hleft hright]
      rfl
    change MemLp (iteratedFieldDerivative period a (fun x => F x • G x)) 2 (liftMeasure period) ∧ _
    rw [he]
    refine ⟨h1.1.add h2.1, ?_⟩
    have hh := fieldL2_add_le period _ _ h1.1 h2.1
    exact hh.trans ((add_le_add h1.2 h2.2).trans_eq (by rw [pow_succ]; ring))

end EulerMixedH5Product
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual base Sobolev transport commutator with no uncontrolled extra derivative. -/

noncomputable section

namespace EulerBaseTransportCommutator

open MeasureTheory EulerSobolev EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  EulerCylinderSobolev EulerRealCylinder EulerVectorCylinder EulerGeneralCylinderAlgebra EulerH6Nonlinear
  EulerMixedH5Product
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The sum of H⁵ norms of the four actual first derivatives. -/
def gradientFiveNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LiftDomain period → F) : ℝ :=
  ∑ i : Fin 4, liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) f)

theorem gradientFiveNorm_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LiftDomain period → F) : 0 ≤ gradientFiveNorm period f :=
  Finset.sum_nonneg fun _ _ => liftSobolevNorm_nonneg period 5 _

theorem derivative_le_gradientFiveNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LiftDomain period → F) (i : Fin 4) :
    liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) f) ≤ gradientFiveNorm period f :=
  Finset.single_le_sum (f := fun j : Fin 4 => liftSobolevNorm period 5 (fieldDerivative period (standardDirection j) f))
    (fun j _ => liftSobolevNorm_nonneg period 5 (fieldDerivative period (standardDirection j) f)) (Finset.mem_univ i)

/-- Six actual derivatives of a field give five derivatives of each first derivative. -/
theorem derivative_memLp_five {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LiftDomain period → F)
    (hfL : ∀ j ≤ 6, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (i : Fin 4) : ∀ j ≤ 5, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) f)) 2 (liftMeasure period) := by
  intro j hj w
  exact word_memLp period (by omega : 1+j ≤ 6) w (fun _ : Fin 1 => i) f hfL

/-- The literal differential commutator D^w(fg)−f D^w g. -/
def scalarCommutator {n : ℕ} (w : Fin n → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3) : LiftDomain period → Vector3 :=
  iteratedFieldDerivative period w (fun x => f x • g x) -
    (fun x => f x • iteratedFieldDerivative period w g x)

omit [Fact (0 < period)] in
/-- Exact commutator recurrence isolates one actual derivative of the scalar coefficient. -/
theorem scalarCommutator_recurrence {n : ℕ} (w : Fin (n+1) → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    scalarCommutator period w f g =
      iteratedFieldDerivative period (Fin.init w)
        (fun x => fieldDerivative period (standardDirection (w (Fin.last n))) f x • g x) +
      scalarCommutator period (Fin.init w) f (fieldDerivative period (standardDirection (w (Fin.last n))) g) := by
  unfold scalarCommutator
  rw [word_init_last period w, fieldDerivative_smul period _ f g hf hg]
  have hleft : ∀ x, ContDiff ℝ ∞ (localFieldLift period
      (fun x => fieldDerivative period (standardDirection (w (Fin.last n))) f x • g x) x) :=
    fun x => (fieldDerivative_smooth period _ f hf x).smul (hg x)
  have hright : ∀ x, ContDiff ℝ ∞ (localFieldLift period
      (fun x => f x • fieldDerivative period (standardDirection (w (Fin.last n))) g x) x) :=
    fun x => (hf x).smul (fieldDerivative_smooth period _ g hg x)
  rw [word_add period (Fin.init w) _ _ hleft hright, word_init_last period w g]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

/-- The commutator cancels its apparent highest derivative before the L² estimate is applied. -/
theorem mixed_scalarCommutator_bound {n l : ℕ} (hnl : n+l ≤ 6)
    (w : Fin n → Fin 4) (v : Fin l → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j ≤ 6, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period))
    (hgL : ∀ j ≤ 5, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2 (liftMeasure period)) :
    MemLp (scalarCommutator period w f (iteratedFieldDerivative period v g)) 2 (liftMeasure period) ∧
    (eLpNorm (scalarCommutator period w f (iteratedFieldDerivative period v g)) 2 (liftMeasure period)).toReal ≤
      ((2 : ℝ)^n-1) * mixedConstant period * gradientFiveNorm period f * liftSobolevNorm period 5 g := by
  induction n generalizing l with
  | zero => simp [scalarCommutator, iteratedFieldDerivative_zero]
  | succ n ih =>
    let i := w (Fin.last n)
    have hgV := iteratedFieldDerivative_smooth period v g hg
    rw [scalarCommutator_recurrence period w f _ hf hgV]
    have h1 := mixed_outer_product_bound period (by omega : n+0+l ≤ 5) (Fin.init w) Fin.elim0 v
      (fieldDerivative period (standardDirection i) f) g (fieldDerivative_smooth period _ f hf) hg
      (derivative_memLp_five period f hfL i) hgL
    have h2 := ih (by omega : n+(l+1) ≤ 6) (Fin.init w) (Fin.cons i v)
    have h3 : (eLpNorm (iteratedFieldDerivative period (Fin.init w)
        (fun x => fieldDerivative period (standardDirection i) f x • iteratedFieldDerivative period v g x))
        2 (liftMeasure period)).toReal ≤ (2 : ℝ)^n * mixedConstant period * gradientFiveNorm period f * liftSobolevNorm period 5 g :=
      h1.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (derivative_le_gradientFiveNorm period f i)
          (mul_nonneg (pow_nonneg (by norm_num) n) (mixedConstant_nonneg period)))
        (liftSobolevNorm_nonneg period 5 g))
    refine ⟨h1.1.add h2.1, ?_⟩
    have hh := fieldL2_add_le period _ _ h1.1 h2.1
    exact hh.trans ((add_le_add h3 h2.2).trans_eq (by rw [pow_succ]; ring))

/-- The actual base commutator through six derivatives has the source's H⁵×H⁵ bound. -/
theorem scalarCommutator_bound {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j ≤ 6, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period))
    (hgL : ∀ j ≤ 5, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2 (liftMeasure period)) :
    MemLp (scalarCommutator period w f g) 2 (liftMeasure period) ∧
    (eLpNorm (scalarCommutator period w f g) 2 (liftMeasure period)).toReal ≤
      ((2 : ℝ)^n-1) * mixedConstant period * gradientFiveNorm period f * liftSobolevNorm period 5 g := by
  exact mixed_scalarCommutator_bound period (by omega : n+0 ≤ 6) w Fin.elim0 f g hf hg hfL hgL

end EulerBaseTransportCommutator
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual transport forcing has the shifted Gevrey H⁶ estimate without a cutoff-plus-one loss. -/

noncomputable section

namespace EulerH6Nonlinear

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerCylinderAlgebra
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives EulerVectorCylinder
  EulerJetProductBounds EulerSpatialSobolevInverse EulerPacketWeights
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

section FiniteSums
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Fact (0 < period)] in
theorem word_zero {n : ℕ} (w : Fin n → Fin 4) :
    iteratedFieldDerivative period w (0 : LiftDomain period → F) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedFieldDerivative_succ, ih]
    ext x
    change fderiv ℝ (fun _ : LiftTangent => (0 : F)) 0 _ = 0
    simp

@[simp] theorem wordSobolevNorm_zero_field (q n : ℕ) :
    wordSobolevNorm period q n (0 : LiftDomain period → F) = 0 := by
  simp [wordSobolevNorm, liftSobolevNorm, word_zero]

omit [Fact (0 < period)] in
theorem smooth_sum {α : Type*} (s : Finset α) (f : α → LiftDomain period → F)
    (hf : ∀ i ∈ s, ∀ x, ContDiff ℝ ∞ (localFieldLift period (f i) x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (∑ i ∈ s, f i) x) := by
  intro x
  have he : localFieldLift period (∑ i ∈ s, f i) x =
      fun y => ∑ i ∈ s, localFieldLift period (f i) x y := by
    funext y
    simp [localFieldLift]
  rw [he]
  exact ContDiff.sum (fun i hi => hf i hi x)

omit [Fact (0 < period)] in
theorem word_sum {α : Type*} (s : Finset α) (f : α → LiftDomain period → F)
    (hf : ∀ i ∈ s, ∀ x, ContDiff ℝ ∞ (localFieldLift period (f i) x))
    {n : ℕ} (w : Fin n → Fin 4) :
    iteratedFieldDerivative period w (∑ i ∈ s, f i) =
      ∑ i ∈ s, iteratedFieldDerivative period w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [word_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      word_add period w (f a) (∑ i ∈ s, f i) (hf a (Finset.mem_insert_self ..))
        (smooth_sum period s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem sum_all_memLp {α : Type*} (s : Finset α) (f : α → LiftDomain period → F)
    (hf : ∀ i ∈ s, ∀ x, ContDiff ℝ ∞ (localFieldLift period (f i) x))
    (hfL2 : ∀ i ∈ s, ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (f i)) 2 (liftMeasure period)) :
    ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (∑ i ∈ s, f i)) 2 (liftMeasure period) := by
  intro j w
  rw [word_sum period s f hf w]
  exact memLp_finsetSum' s (fun i hi => hfL2 i hi j w)

theorem wordSobolevNorm_sum_le {α : Type*} (s : Finset α) (q n : ℕ)
    (f : α → LiftDomain period → F)
    (hf : ∀ i ∈ s, ∀ x, ContDiff ℝ ∞ (localFieldLift period (f i) x))
    (hfL2 : ∀ i ∈ s, ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (f i)) 2 (liftMeasure period)) :
    wordSobolevNorm period q n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wordSobolevNorm period q n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (wordSobolevNorm_add_le period q n (f a) (∑ i ∈ s, f i)
      (hf a (Finset.mem_insert_self ..)) (smooth_sum period s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (hfL2 a (Finset.mem_insert_self ..)) (sum_all_memLp period s f
        (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfL2 i (Finset.mem_insert_of_mem hi)))).trans
      (add_le_add le_rfl (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfL2 i (Finset.mem_insert_of_mem hi))))

end FiniteSums

section Postcomposition
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem wordSobolevNorm_postcomp_le (q n : ℕ) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    wordSobolevNorm period q n (L ∘ f) ≤ wordSobolevNorm period q n f := by
  apply Finset.sum_le_sum
  intro w _
  rw [EulerRealCylinder.iteratedFieldDerivative_postcomp period L w f hf]
  exact postcomp_sobolevNorm_le period q L hL _ (iteratedFieldDerivative_smooth period w f hf)
    (fun j _ v => word_all_memLp period w f hfL2 j v)

end Postcomposition

/-- Actual transport in the four cylinder coordinates; angle is the first coordinate. -/
def transportField (q : ℕ) (b : LiftDomain period → Domain 4) (e : LiftDomain period → Domain q) :
    LiftDomain period → Domain q :=
  ∑ i : Fin 4, (fun x => b x i • fieldDerivative period (standardDirection i) e x)

theorem transport_all_memLp (q : ℕ) (b : LiftDomain period → Domain 4) (e : LiftDomain period → Domain q)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period)) :
    ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (transportField period q b e)) 2 (liftMeasure period) := by
  apply sum_all_memLp period Finset.univ
  · intro i _ x
    exact (postcomp_smooth period (coordinate 4 i) b hb x).smul (fieldDerivative_smooth period _ e he x)
  · intro i _
    exact product_all_memLp period q (coordinate 4 i ∘ b) _
      (postcomp_smooth period _ b hb) (fieldDerivative_smooth period _ e he)
      (fun j w => postcomp_word_memLp period (show j ≤ j by omega) _ b hb (fun r _ v => hbL2 r v) w)
      (derivative_all_memLp period e heL2 i)

/-- The actual transport source has a single derivative on the transported H⁶ block. -/
theorem transport_wordSobolevNorm_bound (q n : ℕ)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Domain q)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period)) :
    wordSobolevNorm period 6 n (transportField period q b e) ≤
      productConstant period q * leibnizConvolution
        (fun l => wordSobolevNorm period 6 l b) (fun l => wordSobolevNorm period 6 (l + 1) e) n := by
  have hbi (i : Fin 4) := postcomp_smooth period (coordinate 4 i) b hb
  have hbiL2 (i : Fin 4) : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (coordinate 4 i ∘ b)) 2 (liftMeasure period) :=
    fun j w => postcomp_word_memLp period (show j ≤ j by omega) _ b hb (fun r _ v => hbL2 r v) w
  have hs := wordSobolevNorm_sum_le period Finset.univ 6 n
    (fun i x => b x i • fieldDerivative period (standardDirection i) e x)
    (fun i _ x => (hbi i x).smul (fieldDerivative_smooth period _ e he x))
    (fun i _ => product_all_memLp period q (coordinate 4 i ∘ b) _ (hbi i)
      (fieldDerivative_smooth period _ e he) (hbiL2 i) (derivative_all_memLp period e heL2 i))
  apply hs.trans
  calc
    _ ≤ ∑ i : Fin 4, productConstant period q * leibnizConvolution
        (fun l => wordSobolevNorm period 6 l b)
        (fun l => wordSobolevNorm period 6 l (fieldDerivative period (standardDirection i) e)) n := by
      apply Finset.sum_le_sum
      intro i _
      have hp := product_wordSobolevNorm_bound period q n (coordinate 4 i ∘ b) _ (hbi i)
        (fieldDerivative_smooth period _ e he) (hbiL2 i) (derivative_all_memLp period e heL2 i)
      apply hp.trans
      apply mul_le_mul_of_nonneg_left _ (productConstant_nonneg period q)
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (wordSobolevNorm_postcomp_le period 6 l (coordinate 4 i) (coordinate_norm_le 4 i) b hb hbL2)
          (Nat.cast_nonneg _)) (wordSobolevNorm_nonneg period 6 (n-l) _)
    _ = _ := by
      rw [← Finset.mul_sum, sum_leibnizConvolution_right]
      simp_rw [← wordSobolevNorm_succ]

/-- Source18's transport forcing bound, with every velocity derivative at or below the cutoff N. -/
theorem transport_shifted_weighted_bound (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Domain q)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period)) :
    (∑ n ∈ Finset.range N, ((n+1 : ℕ) : ℝ) * weight ρ (n+1) *
      wordSobolevNorm period 6 n (transportField period q b e)) ≤
      2 * productConstant period q *
        (∑ l ∈ Finset.range (N+1), weight ρ l * wordSobolevNorm period 6 l b) *
        (∑ j ∈ Finset.range (N+1), (j : ℝ) * weight ρ j * wordSobolevNorm period 6 j e) := by
  calc
    _ ≤ ∑ n ∈ Finset.range N, ((n+1 : ℕ) : ℝ) * weight ρ (n+1) *
        (productConstant period q * leibnizConvolution
          (fun l => wordSobolevNorm period 6 l b) (fun l => wordSobolevNorm period 6 (l+1) e) n) := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left (transport_wordSobolevNorm_bound period q n b e hb he hbL2 heL2)
        (mul_nonneg (Nat.cast_nonneg _) (weight_pos hρ _).le)
    _ = productConstant period q * (∑ n ∈ Finset.range N, ∑ l ∈ Finset.range (n+1),
        ((n+1 : ℕ) : ℝ) * weight ρ (n+1) * (n.choose l : ℝ) *
          wordSobolevNorm period 6 l b * wordSobolevNorm period 6 (n-l+1) e) := by
      simp only [leibnizConvolution, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left
        (EulerWeightedConvolution.shifted_source_sum ρ hρ N
          (fun l => wordSobolevNorm period 6 l b) (fun l => wordSobolevNorm period 6 l e)
          (fun l => wordSobolevNorm_nonneg period 6 l b) (fun l => wordSobolevNorm_nonneg period 6 l e))
        (productConstant_nonneg period q)
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h

end EulerH6Nonlinear
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual fixed-H⁶ external scalar multiplication commutators with positive-order binomial bounds. -/

noncomputable section

namespace EulerExternalScalarCommutator

open MeasureTheory EulerSobolev EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  EulerCylinderSobolev EulerRealCylinder EulerVectorCylinder EulerH6Nonlinear EulerBaseTransportCommutator
  EulerJetProductBounds EulerSpatialSobolevInverse
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

section Subtraction
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Fact (0 < period)] in
theorem fieldDerivative_sub (a : LiftTangent) (f g : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    fieldDerivative period a (f-g) = fieldDerivative period a f-fieldDerivative period a g := by
  funext x
  have h := (((hf x).differentiable (by simp)) 0).hasFDerivAt.sub (((hg x).differentiable (by simp)) 0).hasFDerivAt
  exact congrArg (fun A : LiftTangent →L[ℝ] F => A a) h.fderiv

omit [Fact (0 < period)] in
theorem word_sub {n : ℕ} (w : Fin n → Fin 4) (f g : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    iteratedFieldDerivative period w (f-g) = iteratedFieldDerivative period w f-iteratedFieldDerivative period w g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedFieldDerivative_succ, ih (Fin.tail w), fieldDerivative_sub period _ _ _
      (iteratedFieldDerivative_smooth period _ f hf) (iteratedFieldDerivative_smooth period _ g hg)]
    rfl

end Subtraction

omit [Fact (0 < period)] in
theorem scalarCommutator_smooth {n : ℕ} (w : Fin n → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (scalarCommutator period w f g) x) :=
  fun x => (iteratedFieldDerivative_smooth period w (fun x => f x • g x) (fun y => (hf y).smul (hg y)) x).sub
    ((hf x).smul (iteratedFieldDerivative_smooth period w g hg x))

theorem scalarCommutator_all_memLp {n : ℕ} (w : Fin n → Fin 4)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2 (liftMeasure period)) :
    ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u (scalarCommutator period w f g)) 2 (liftMeasure period) := by
  intro j u
  rw [scalarCommutator, word_sub period u (iteratedFieldDerivative period w (fun x => f x • g x))
    (fun x => f x • iteratedFieldDerivative period w g x)
    (iteratedFieldDerivative_smooth period w (fun x => f x • g x) (fun x => (hf x).smul (hg x)))
    (fun x => (hf x).smul (iteratedFieldDerivative_smooth period w g hg x))]
  exact (word_all_memLp period w _ (product_all_memLp period 3 f g hf hg hfL hgL) j u).sub
    (product_all_memLp period 3 f _ hf (iteratedFieldDerivative_smooth period w g hg) hfL
      (word_all_memLp period w g hgL) j u)

/-- Sum of actual H⁶ norms of external commutators at one order. -/
def commutatorH6Norm (n : ℕ) (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3) : ℝ :=
  ∑ w : Fin n → Fin 4, liftSobolevNorm period 6 (scalarCommutator period w f g)

theorem commutatorH6Norm_nonneg (n : ℕ) (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3) :
    0 ≤ commutatorH6Norm period n f g := Finset.sum_nonneg fun _ _ => liftSobolevNorm_nonneg period 6 _

@[simp] theorem commutatorH6Norm_zero (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3) :
    commutatorH6Norm period 0 f g = 0 := by
  simp [commutatorH6Norm, scalarCommutator, iteratedFieldDerivative_zero, liftSobolevNorm, EulerH6Nonlinear.word_zero]

/-- The exact differential recurrence gives a recurrence of the actual fixed-base Sobolev norms. -/
theorem commutatorH6Norm_succ_le (n : ℕ) (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2 (liftMeasure period)) :
    commutatorH6Norm period (n+1) f g ≤ ∑ i : Fin 4,
      (wordSobolevNorm period 6 n (fun x => fieldDerivative period (standardDirection i) f x • g x) +
        commutatorH6Norm period n f (fieldDerivative period (standardDirection i) g)) := by
  rw [commutatorH6Norm, sum_word_snoc]
  apply Finset.sum_le_sum
  intro i _
  rw [wordSobolevNorm, commutatorH6Norm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  rw [scalarCommutator_recurrence period _ f g hf hg]
  have hi : (Fin.snoc (α := fun _ : Fin (n+1) => Fin 4) w i) (Fin.last n) = i := by simp [Fin.snoc]
  simp only [Fin.init_snoc, hi]
  have hdf := fieldDerivative_smooth period (standardDirection i) f hf
  have hdg := fieldDerivative_smooth period (standardDirection i) g hg
  have hdfL := derivative_all_memLp period f hfL i
  have hdgL := derivative_all_memLp period g hgL i
  exact sobolev_add_le period 6 _ _
    (iteratedFieldDerivative_smooth period w _ (fun x => (hdf x).smul (hg x)))
    (scalarCommutator_smooth period w f _ hf hdg)
    (fun j _ u => word_all_memLp period w _ (product_all_memLp period 3 _ g hdf hg hdfL hgL) j u)
    (fun j _ u => scalarCommutator_all_memLp period w f _ hf hdg hfL hdgL j u)

/-- The actual external commutator has exactly the positive-coefficient-order binomial convolution. -/
theorem commutatorH6Norm_bound (n : ℕ) (f : LiftDomain period → ℝ) (g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u g) 2 (liftMeasure period)) :
    commutatorH6Norm period n f g ≤ productConstant period 3 *
      commutatorConvolution (fun l => wordSobolevNorm period 6 l f) (fun l => wordSobolevNorm period 6 l g) n := by
  induction n generalizing f g with
  | zero => simp [commutatorConvolution_eq_sum]
  | succ n ih =>
    apply (commutatorH6Norm_succ_le period n f g hf hg hfL hgL).trans
    calc
      _ ≤ ∑ i : Fin 4, (productConstant period 3 * leibnizConvolution
          (fun l => wordSobolevNorm period 6 l (fieldDerivative period (standardDirection i) f))
          (fun l => wordSobolevNorm period 6 l g) n + productConstant period 3 * commutatorConvolution
          (fun l => wordSobolevNorm period 6 l f)
          (fun l => wordSobolevNorm period 6 l (fieldDerivative period (standardDirection i) g)) n) := by
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add (product_wordSobolevNorm_bound period 3 n _ g
          (fieldDerivative_smooth period _ f hf) hg (derivative_all_memLp period f hfL i) hgL)
          (ih f _ hf (fieldDerivative_smooth period _ g hg) hfL (derivative_all_memLp period g hgL i))
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_leibnizConvolution_left, sum_commutatorConvolution_right, commutatorConvolution_succ]
        simp_rw [← wordSobolevNorm_succ]
        ring

end EulerExternalScalarCommutator
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual external transport commutator and its cutoff-independent Gevrey radius-loss estimate. -/

noncomputable section

namespace EulerExternalTransportCommutator

open MeasureTheory EulerSobolev EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  EulerCylinderSobolev EulerRealCylinder EulerVectorCylinder EulerH6Nonlinear EulerBaseTransportCommutator
  EulerExternalScalarCommutator EulerJetProductBounds EulerSpatialSobolevInverse EulerPacketWeights EulerLiftedCurl
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
/-- Actual coordinate words commute with each constant-direction derivative of a smooth field. -/
theorem word_derivative_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (w : Fin n → Fin 4) (a : LiftTangent) (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    iteratedFieldDerivative period w (fieldDerivative period a f) =
      fieldDerivative period a (iteratedFieldDerivative period w f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedFieldDerivative_succ, ih (Fin.tail w)]
    funext x
    exact fieldDerivatives_commute period _ _ _ (iteratedFieldDerivative_smooth period (Fin.tail w) f hf) x

/-- The literal external transport commutator D^w(b·∇e)−b·∇D^w e. -/
def transportCommutator {n : ℕ} (w : Fin n → Fin 4)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Vector3) : LiftDomain period → Vector3 :=
  iteratedFieldDerivative period w (transportField period 3 b e) -
    transportField period 3 b (iteratedFieldDerivative period w e)

omit [Fact (0 < period)] in
/-- The actual transport commutator is exactly the sum of the scalar multiplication commutators. -/
theorem transportCommutator_eq_sum {n : ℕ} (w : Fin n → Fin 4)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Vector3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x)) :
    transportCommutator period w b e = ∑ i : Fin 4,
      scalarCommutator period w (coordinate 4 i ∘ b) (fieldDerivative period (standardDirection i) e) := by
  unfold transportCommutator transportField
  rw [word_sum period Finset.univ (fun i : Fin 4 => fun x => b x i • fieldDerivative period (standardDirection i) e x) (fun i _ x =>
    (postcomp_smooth period (coordinate 4 i) b hb x).smul (fieldDerivative_smooth period (standardDirection i) e he x)) w,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [scalarCommutator, word_derivative_comm period w (standardDirection i) e he]
  rfl

/-- Sum of the actual H⁶ norms of all external transport commutators at one order. -/
def transportCommutatorNorm (n : ℕ) (b : LiftDomain period → Domain 4) (e : LiftDomain period → Vector3) : ℝ :=
  ∑ w : Fin n → Fin 4, liftSobolevNorm period 6 (transportCommutator period w b e)

/-- Positivity allows monotonicity of the coefficient sequence in the genuine commutator convolution. -/
theorem commutatorConvolution_mono_left (n : ℕ) (A A' B : ℕ → ℝ)
    (hA : ∀ l, A l ≤ A' l) (hB : ∀ l, 0 ≤ B l) :
    commutatorConvolution A B n ≤ commutatorConvolution A' B n := by
  rw [commutatorConvolution_eq_sum, commutatorConvolution_eq_sum]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hA (l+1)) (Nat.cast_nonneg _)) (hB _)

/-- The actual external transport commutator has no undifferentiated-velocity term. -/
theorem transportCommutatorNorm_bound (n : ℕ)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Vector3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u b) 2 (liftMeasure period))
    (heL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u e) 2 (liftMeasure period)) :
    transportCommutatorNorm period n b e ≤ productConstant period 3 *
      commutatorConvolution (fun l => wordSobolevNorm period 6 l b)
        (fun l => wordSobolevNorm period 6 (l+1) e) n := by
  have hbi (i : Fin 4) := postcomp_smooth period (coordinate 4 i) b hb
  have hbiL (i : Fin 4) : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (coordinate 4 i ∘ b)) 2 (liftMeasure period) :=
    fun j w => postcomp_word_memLp period (show j ≤ j by omega) _ b hb (fun r _ v => hbL r v) w
  have hw (w : Fin n → Fin 4) : liftSobolevNorm period 6 (transportCommutator period w b e) ≤
      ∑ i : Fin 4, liftSobolevNorm period 6
        (scalarCommutator period w (coordinate 4 i ∘ b) (fieldDerivative period (standardDirection i) e)) := by
    rw [transportCommutator_eq_sum period w b e hb he]
    have h := wordSobolevNorm_sum_le period Finset.univ 6 0
      (fun i => scalarCommutator period w (coordinate 4 i ∘ b) (fieldDerivative period (standardDirection i) e))
      (fun i _ => scalarCommutator_smooth period w _ _ (hbi i) (fieldDerivative_smooth period _ e he))
      (fun i _ => scalarCommutator_all_memLp period w _ _ (hbi i) (fieldDerivative_smooth period _ e he)
        (hbiL i) (derivative_all_memLp period e heL i))
    simpa only [wordSobolevNorm_zero] using h
  have hsum := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (Fin n → Fin 4))) => hw w)
  rw [Finset.sum_comm] at hsum
  apply hsum.trans
  calc
    _ ≤ ∑ i : Fin 4, productConstant period 3 * commutatorConvolution
        (fun l => wordSobolevNorm period 6 l b)
        (fun l => wordSobolevNorm period 6 l (fieldDerivative period (standardDirection i) e)) n := by
      apply Finset.sum_le_sum
      intro i _
      have hi := commutatorH6Norm_bound period n _ _ (hbi i) (fieldDerivative_smooth period _ e he)
        (hbiL i) (derivative_all_memLp period e heL i)
      apply hi.trans
      apply mul_le_mul_of_nonneg_left _ (productConstant_nonneg period 3)
      exact commutatorConvolution_mono_left n _ _ _
        (fun l => wordSobolevNorm_postcomp_le period 6 l (coordinate 4 i) (coordinate_norm_le 4 i) b hb hbL)
        (fun l => wordSobolevNorm_nonneg period 6 l _)
    _ = _ := by
      rw [← Finset.mul_sum, sum_commutatorConvolution_right]
      simp_rw [← wordSobolevNorm_succ]

/-- The actual external transport commutator obeys the radius-loss bound with no cutoff-dependent constant or cutoff-plus-one velocity. -/
theorem transportCommutator_weighted_bound (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Vector3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u b) 2 (liftMeasure period))
    (heL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u e) 2 (liftMeasure period)) :
    (∑ n ∈ Finset.range (N+1), weight ρ n * transportCommutatorNorm period n b e) ≤
      productConstant period 3 * ρ⁻¹ *
        (∑ l ∈ Finset.range (N+1), weight ρ l * wordSobolevNorm period 6 l b) *
        (∑ j ∈ Finset.range (N+1), (j : ℝ)*weight ρ j * wordSobolevNorm period 6 j e) := by
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1), weight ρ n * (productConstant period 3 * commutatorConvolution
        (fun l => wordSobolevNorm period 6 l b) (fun l => wordSobolevNorm period 6 (l+1) e) n) :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (transportCommutatorNorm_bound period n b e hb he hbL heL) (weight_pos hρ n).le
    _ = productConstant period 3 * (∑ n ∈ Finset.range (N+1), ∑ l ∈ Finset.range n,
        weight ρ n * (n.choose (l+1) : ℝ) * wordSobolevNorm period 6 (l+1) b * wordSobolevNorm period 6 (n-l) e) := by
      simp only [commutatorConvolution_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro l hl
      have hn : n-(l+1)+1 = n-l := by have := Finset.mem_range.mp hl; omega
      rw [hn]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (EulerWeightedConvolution.external_commutator_sum ρ hρ N
        (fun l => wordSobolevNorm period 6 l b) (fun l => wordSobolevNorm period 6 l e)
        (fun l => wordSobolevNorm_nonneg period 6 l b) (fun l => wordSobolevNorm_nonneg period 6 l e))
      (productConstant_nonneg period 3)).trans_eq (by ring)

end EulerExternalTransportCommutator
end
end EulerChunkUnit


