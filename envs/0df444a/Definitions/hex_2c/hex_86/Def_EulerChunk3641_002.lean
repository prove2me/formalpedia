-- Prove2me | Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
-- name    : EulerChunk3641_002
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T02:40:04.015593+00:00
-- url     : https://prove2.me/theorems/2c86d3dc-5e08-5b6d-a85f-2510ebef5c4c
-- title:
--   Euler blowup chunk 2 (#3641)
-- statement:
--   Chunk 2 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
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

noncomputable section
noncomputable section
open Set MeasureTheory
namespace EulerTerminalEnergy

open InnerProductSpace

theorem integral_sq_le_length_mul (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, (g t) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let c := (∫ t in a..b, g t) / (b - a)
  have hgi := hg.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hgs := (hg.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  change IntervalIntegrable (fun t => (g t) ^ 2) volume a b at hgs
  have hn := intervalIntegral.integral_nonneg (μ := volume) hab.le
    (fun t _ => sq_nonneg (g t - c))
  have hex : (fun t => (g t - c) ^ 2) =
      (fun t => (g t) ^ 2 - 2 * c * g t + c ^ 2) := by
    funext t
    ring
  rw [hex, intervalIntegral.integral_add (hgs.sub (hgi.const_mul (2 * c)))
    intervalIntegrable_const, intervalIntegral.integral_sub hgs (hgi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hn
  simp only [smul_eq_mul] at hn
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hc : c * (b - a) = ∫ t in a..b, g t := div_mul_cancel₀ _ hlen.ne'
  have := mul_nonneg hlen.le hn
  nlinarith [sq_nonneg ((b - a) * c - ∫ t in a..b, g t)]

theorem norm_integral_sq_le_length_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    ‖∫ t in a..b, g t‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖g t‖ ^ 2 := by
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) hab
  have hq := integral_sq_le_length_mul (fun t => ‖g t‖) hab hg.norm
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hq

theorem terminal_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (η v : ℝ → E) {S t : ℝ} (ht : t ≤ S)
    (hv : ContinuousOn v (Icc t S))
    (hη : ∀ s ∈ Icc t S, HasDerivAt η (v s) s) (hS : η S = 0) :
    ‖η t‖ ^ 2 ≤ (S - t) * ∫ s in t..S, ‖v s‖ ^ 2 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hη s ((uIcc_of_le ht) ▸ hs))
    (hv.intervalIntegrable_of_Icc ht)
  have hn := norm_integral_sq_le_length_mul v ht hv
  simpa only [he, hS, zero_sub, norm_neg] using hn

theorem terminal_poincare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (η v : ℝ → E) {S : ℝ} (hS0 : 0 ≤ S)
    (hv : ContinuousOn v (Icc 0 S))
    (hη : ∀ t ∈ Icc 0 S, HasDerivAt η (v t) t) (hS : η S = 0) :
    (∫ t in 0..S, ‖η t‖ ^ 2) ≤ S ^ 2 / 2 * ∫ t in 0..S, ‖v t‖ ^ 2 := by
  let energy := ∫ t in 0..S, ‖v t‖ ^ 2
  have hvi : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume 0 S :=
    (hv.norm.pow 2).intervalIntegrable_of_Icc hS0
  have hηc : ContinuousOn η (Icc 0 S) :=
    fun t ht => (hη t ht).continuousAt.continuousWithinAt
  have hp : ∀ t ∈ Icc 0 S, ‖η t‖ ^ 2 ≤ (S - t) * energy := by
    intro t ht
    have hsub : Icc t S ⊆ Icc 0 S := Icc_subset_Icc_left ht.1
    have htrace := terminal_trace η v ht.2 (hv.mono hsub)
      (fun s hs => hη s (hsub hs)) hS
    have hi := intervalIntegral.integral_mono_interval (μ := volume)
      ht.1 ht.2 (le_refl S) (Filter.Eventually.of_forall (fun t => sq_nonneg ‖v t‖)) hvi
    exact htrace.trans (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ht.2))
  have hm := intervalIntegral.integral_mono_on (μ := volume) hS0
    ((hηc.norm.pow 2).intervalIntegrable_of_Icc hS0)
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
      (a := 0) (b := S)) hp
  have he : (∫ t in 0..S, (S - t) * energy) = S ^ 2 / 2 * energy := by
    have hic : IntervalIntegrable (fun _ : ℝ => S) volume 0 S := intervalIntegrable_const
    have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 S :=
      continuous_id.intervalIntegrable 0 S
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub hic hid,
      intervalIntegral.integral_const, integral_id]
    simp only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), smul_eq_mul]
    ring
  exact hm.trans_eq he

theorem localized_boundary_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M A R : E →L[ℝ] E) (Be Bc C₁ C₂ r L : ℝ)
    (hBc : 0 ≤ Bc) (hC : 0 ≤ L - Bc * C₁)
    (hA : ∀ z, 0 ≤ ⟪A z, z⟫_ℝ)
    (hM : ∀ z, -Be * ‖z‖ ^ 2 - Bc * ‖R z‖ ^ 2 ≤ ⟪M z, z⟫_ℝ)
    (hR : ∀ z, ‖R z‖ ^ 2 ≤ C₁ * ⟪A z, z⟫_ℝ + C₂ * r ^ 3 * ‖z‖ ^ 2)
    (z : E) :
    -(Be + C₂ * Bc * r ^ 3) * ‖z‖ ^ 2 ≤
      ⟪M z, z⟫_ℝ + L * ⟪A z, z⟫_ℝ := by
  have h1 := mul_le_mul_of_nonneg_left (hR z) hBc
  have h2 := mul_nonneg hC (hA z)
  nlinarith [hM z]

theorem mean_form_coercive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (η v : ℝ → E) (H : ℝ → E →L[ℝ] E) (M A : E →L[ℝ] E)
    (S K B L : ℝ) (hS0 : 0 ≤ S) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hsmall : K * S ^ 2 / 2 + B * S ≤ 1 / 2)
    (hv : ContinuousOn v (Icc 0 S)) (hH : ContinuousOn H (Icc 0 S))
    (hη : ∀ t ∈ Icc 0 S, HasDerivAt η (v t) t) (hS : η S = 0)
    (hpot : ∀ t ∈ Icc 0 S, ∀ z, ⟪H t z, z⟫_ℝ ≤ K * ‖z‖ ^ 2)
    (hboundary : ∀ z, -B * ‖z‖ ^ 2 ≤ ⟪M z, z⟫_ℝ + L * ⟪A z, z⟫_ℝ) :
    (∫ t in 0..S, ‖v t‖ ^ 2) / 2 ≤
      (∫ t in 0..S, ‖v t‖ ^ 2 - ⟪H t (η t), η t⟫_ℝ) +
        ⟪M (η 0), η 0⟫_ℝ + L * ⟪A (η 0), η 0⟫_ℝ := by
  have hηc : ContinuousOn η (Icc 0 S) :=
    fun t ht => (hη t ht).continuousAt.continuousWithinAt
  have hvi : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume 0 S :=
    (hv.norm.pow 2).intervalIntegrable_of_Icc hS0
  have hηi : IntervalIntegrable (fun t => ‖η t‖ ^ 2) volume 0 S :=
    (hηc.norm.pow 2).intervalIntegrable_of_Icc hS0
  have hHi : IntervalIntegrable (fun t => ⟪H t (η t), η t⟫_ℝ) volume 0 S :=
    ((hH.clm_apply hηc).inner hηc).intervalIntegrable_of_Icc hS0
  have hip := intervalIntegral.integral_mono_on hS0 hHi (hηi.const_mul K)
    (fun t ht => hpot t ht (η t))
  rw [intervalIntegral.integral_const_mul] at hip
  have htrace := terminal_trace η v hS0 hv hη hS
  simp only [sub_zero] at htrace
  have hpoin := terminal_poincare η v hS0 hv hη hS
  have h1 := mul_le_mul_of_nonneg_left hpoin hK
  have h2 := mul_le_mul_of_nonneg_left htrace hB
  have he : 0 ≤ ∫ t in 0..S, ‖v t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hS0 (fun t _ => sq_nonneg ‖v t‖)
  have h3 := mul_le_mul_of_nonneg_right hsmall he
  rw [intervalIntegral.integral_sub hvi hHi]
  nlinarith [hboundary (η 0)]

end EulerTerminalEnergy

end

section

namespace EulerIntervalTrace

open Set MeasureTheory EulerTerminalEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem norm_sub_sq_le_interval_energy (f v : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b)) (hf : ∀ t ∈ Icc a b, HasDerivAt f (v t) t)
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖f t - f s‖ ^ 2 ≤ (b - a) * ∫ r in a..b, ‖v r‖ ^ 2 := by
  have hvi : IntervalIntegrable (fun r => ‖v r‖ ^ 2) volume a b :=
    (hv.norm.pow 2).intervalIntegrable_of_Icc hab
  have hpos : 0 ≤ ∫ r in a..b, ‖v r‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun r _ => sq_nonneg _)
  wlog hst : s ≤ t generalizing s t
  · have h := this t s ht hs (le_of_lt (lt_of_not_ge hst))
    simpa only [norm_sub_rev] using h
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hf r (hsub ((uIcc_of_le hst) ▸ hr)))
    ((hv.mono hsub).intervalIntegrable_of_Icc hst)
  have hq := norm_integral_sq_le_length_mul v hst (hv.mono hsub)
  rw [he] at hq
  have hi := intervalIntegral.integral_mono_interval hs.1 hst ht.2
    (Filter.Eventually.of_forall (fun r => sq_nonneg ‖v r‖)) hvi
  exact hq.trans ((mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hst)).trans
    (mul_le_mul_of_nonneg_right (by linarith [hs.1, ht.2] : t - s ≤ b - a) hpos))

/-- Point evaluation on an interval is bounded by the actual zeroth and first derivative energies. -/
theorem pointwise_H1_trace (f v : ℝ → E) (a b : ℝ) (hab : a < b)
    (hv : ContinuousOn v (Icc a b)) (hf : ∀ t ∈ Icc a b, HasDerivAt f (v t) t)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖f t‖ ^ 2 ≤ 2 / (b - a) * (∫ s in a..b, ‖f s‖ ^ 2) +
      2 * (b - a) * (∫ s in a..b, ‖v s‖ ^ 2) := by
  have hc : ContinuousOn f (Icc a b) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  have hfi := (hc.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  let V := ∫ s in a..b, ‖v s‖ ^ 2
  have hp (s : ℝ) (hs : s ∈ Icc a b) :
      ‖f t‖ ^ 2 ≤ 2 * ‖f s‖ ^ 2 + 2 * (b - a) * V := by
    have hd := norm_sub_sq_le_interval_energy f v a b hab.le hv hf s t hs ht
    have hn : ‖f t‖ ≤ ‖f t - f s‖ + ‖f s‖ := by
      calc
        _ = ‖(f t - f s) + f s‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    dsimp [V]
    nlinarith [norm_nonneg (f t), norm_nonneg (f s), norm_nonneg (f t - f s),
      sq_nonneg (‖f t - f s‖ - ‖f s‖)]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (intervalIntegrable_const (c := ‖f t‖ ^ 2))
    ((hfi.const_mul 2).add intervalIntegrable_const) hp
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hfi.const_mul 2) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  have hlen : 0 < b - a := sub_pos.mpr hab
  apply (mul_le_mul_iff_right₀ hlen).mp
  dsimp [V] at hi ⊢
  have he : (b - a) * (2 / (b - a) * (∫ s in a..b, ‖f s‖ ^ 2) +
      2 * (b - a) * (∫ s in a..b, ‖v s‖ ^ 2)) =
      2 * (∫ s in a..b, ‖f s‖ ^ 2) + (b - a) *
        (2 * (b - a) * (∫ s in a..b, ‖v s‖ ^ 2)) := by
    field_simp [hlen.ne']
  rw [he]
  exact hi

end EulerIntervalTrace

end

section

/-! Quantitative endpoint selection in the activation step, equations (26)–(27). -/

namespace EulerDNSelection

open InnerProductSpace

theorem positive_cross_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Λ : E →L[ℝ] E) (hΛ : Λ.IsPositive) (p q : E) :
    ⟪Λ p, q⟫_ℝ ^ 2 ≤ ⟪Λ p, p⟫_ℝ * ⟪Λ q, q⟫_ℝ := by
  have hsym : ⟪Λ q, p⟫_ℝ = ⟪Λ p, q⟫_ℝ := by
    rw [hΛ.inner_left_eq_inner_right, real_inner_comm]
  have hquad : ∀ t : ℝ, 0 ≤ ⟪Λ p, p⟫_ℝ * (t * t) +
      (2 * ⟪Λ p, q⟫_ℝ) * t + ⟪Λ q, q⟫_ℝ := by
    intro t
    have ht := hΛ.inner_nonneg_left (t • p + q)
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hsym] at ht
    nlinarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith

/-- A positive semidefinite endpoint matrix, perturbed by a unit shear and a small
matrix with negative first diagonal entry, allows the required polarized output. -/
theorem select_endpoint
    (C ε a b d cpp cpq cqp cqq : ℝ)
    (hC : 1 ≤ C) (hε : 0 ≤ ε) (hsmall : 16 * (C + 1) * ε ≤ 1)
    (ha : 0 ≤ a) (had : b ^ 2 ≤ a * d) (hd : 0 ≤ d)
    (haC : a ≤ C) (hbC : |b| ≤ C)
    (hpp : cpp < 0) (hppε : |cpp| ≤ ε)
    (hpq : |cpq| ≤ ε) (hqp : |cqp| ≤ ε) (hqq : |cqq| ≤ ε) :
    ∃ yp yq : ℝ,
      (b - 1 - cqp) * yp + (d - cqq) * yq = 1 ∧
      -8 * (C + 1) ≤ (a - cpp) * yp + (b - cpq) * yq ∧
      (a - cpp) * yp + (b - cpq) * yq ≤ 0 ∧
      |yp| + |yq| ≤ 8 * (C + 1) := by
  have hεsmall : ε ≤ 1 / 16 := by
    nlinarith [mul_nonneg (show 0 ≤ C by linarith) hε]
  have hu : 0 < a - cpp := by linarith
  have huC : a - cpp ≤ C + ε := by
    have := (abs_le.mp hppε).1
    linarith
  rcases le_or_gt b (1 / 2) with hb | hb
  · let D := 1 + cqp - b
    have hD : 1 / 3 ≤ D := by
      have := (abs_le.mp hqp).1
      dsimp [D]
      linarith
    have hDpos : 0 < D := by linarith
    have hDne : D ≠ 0 := ne_of_gt hDpos
    have hquot : (a - cpp) / D ≤ 8 * (C + 1) := by
      apply (div_le_iff₀ hDpos).2
      nlinarith [mul_nonneg (show 0 ≤ C + 1 by linarith)
        (show 0 ≤ D - 1 / 3 by linarith)]
    have hinv : 1 / D ≤ 3 := (div_le_iff₀ hDpos).2 (by linarith)
    refine ⟨-1 / D, 0, ?_, ?_, ?_, ?_⟩
    · have heq : b - 1 - cqp = -D := by dsimp [D]; ring
      rw [heq, mul_zero, add_zero]
      field_simp
    · have heq : (a - cpp) * (-1 / D) + (b - cpq) * 0 = -(a - cpp) / D := by ring
      rw [heq, neg_div]
      linarith
    · have heq : (a - cpp) * (-1 / D) + (b - cpq) * 0 = -((a - cpp) / D) := by ring
      rw [heq]
      exact neg_nonpos.mpr (div_nonneg hu.le hDpos.le)
    · simp only [abs_zero, add_zero, abs_div, abs_neg, abs_one, abs_of_pos hDpos]
      linarith
  · let Δ := (a - cpp) * (d - cqq) - (b - 1 - cqp) * (b - cpq)
    have hbpos : 0 ≤ b := by linarith
    have hb_bound : b ≤ C := (abs_le.mp hbC).2
    have hud : b ^ 2 ≤ (a - cpp) * d := by
      nlinarith [mul_nonneg (show 0 ≤ -cpp by linarith) hd]
    have hucqq : (a - cpp) * cqq ≤ (C + ε) * ε :=
      (mul_le_mul_of_nonneg_left (abs_le.mp hqq).2 hu.le).trans
        (mul_le_mul_of_nonneg_right huC hε)
    have hbpq : -(C * ε) ≤ b * cpq := by
      have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hpq).1 hbpos
      have h₂ := mul_le_mul_of_nonneg_right hb_bound hε
      nlinarith
    have hbqp : -(C * ε) ≤ b * cqp := by
      have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hqp).1 hbpos
      have h₂ := mul_le_mul_of_nonneg_right hb_bound hε
      nlinarith
    have hprod : cqp * cpq ≤ ε ^ 2 := by
      calc
        cqp * cpq ≤ |cqp * cpq| := le_abs_self _
        _ = |cqp| * |cpq| := abs_mul _ _
        _ ≤ ε * ε := mul_le_mul hqp hpq (abs_nonneg _) hε
        _ = ε ^ 2 := by ring
    have hΔ : 1 / 4 ≤ Δ := by
      have hpq_upper := (abs_le.mp hpq).2
      have hεsq : ε ^ 2 ≤ ε := by nlinarith
      dsimp [Δ]
      nlinarith
    have hΔpos : 0 < Δ := by linarith
    have hΔne : Δ ≠ 0 := ne_of_gt hΔpos
    have hnum : |b - cpq| ≤ C + ε :=
      (abs_sub b cpq).trans (add_le_add hbC hpq)
    have huabs : |a - cpp| ≤ C + ε := by rwa [abs_of_pos hu]
    have hnorm : |-(b - cpq) / Δ| + |(a - cpp) / Δ| ≤ 8 * (C + 1) := by
      rw [abs_div, abs_div, abs_neg, abs_of_pos hΔpos, ← add_div]
      apply (div_le_iff₀ hΔpos).2
      nlinarith [mul_nonneg (show 0 ≤ C + 1 by linarith)
        (show 0 ≤ Δ - 1 / 4 by linarith)]
    refine ⟨-(b - cpq) / Δ, (a - cpp) / Δ, ?_, ?_, ?_, hnorm⟩
    · field_simp [hΔne]
      dsimp [Δ]
      ring
    · have heq : (a - cpp) * (-(b - cpq) / Δ) +
          (b - cpq) * ((a - cpp) / Δ) = 0 := by ring
      rw [heq]
      linarith
    · have heq : (a - cpp) * (-(b - cpq) / Δ) +
          (b - cpq) * ((a - cpp) / Δ) = 0 := by ring
      rw [heq]

/-- The endpoint choice at an arbitrary positive shear scale `h`. -/
theorem select_endpoint_scaled
    (C ε h a b d cpp cpq cqp cqq : ℝ)
    (hC : 1 ≤ C) (hε : 0 ≤ ε) (hsmall : 16 * (C + 1) * ε ≤ 1)
    (hh : 0 < h) (ha : 0 ≤ a) (had : b ^ 2 ≤ a * d) (hd : 0 ≤ d)
    (haC : a ≤ C * h) (hbC : |b| ≤ C * h)
    (hpp : cpp < 0) (hppε : |cpp| ≤ ε * h)
    (hpq : |cpq| ≤ ε * h) (hqp : |cqp| ≤ ε * h) (hqq : |cqq| ≤ ε * h) :
    ∃ yp yq : ℝ,
      (b - h - cqp) * yp + (d - cqq) * yq = 1 ∧
      -8 * (C + 1) ≤ (a - cpp) * yp + (b - cpq) * yq ∧
      (a - cpp) * yp + (b - cpq) * yq ≤ 0 ∧
      |yp| + |yq| ≤ 8 * (C + 1) / h := by
  have habs (x R : ℝ) (hx : |x| ≤ R * h) : |x / h| ≤ R := by
    rw [abs_div, abs_of_pos hh]
    exact (div_le_iff₀ hh).2 hx
  have hpsd : (b / h) ^ 2 ≤ (a / h) * (d / h) := by
    rw [div_pow, div_mul_div_comm, ← pow_two]
    exact div_le_div_of_nonneg_right had (sq_nonneg h)
  obtain ⟨yp, yq, hwq, hwpl, hwpu, hnorm⟩ := select_endpoint C ε
    (a / h) (b / h) (d / h) (cpp / h) (cpq / h) (cqp / h) (cqq / h)
    hC hε hsmall (div_nonneg ha hh.le) hpsd (div_nonneg hd hh.le)
    ((div_le_iff₀ hh).2 haC) (habs b C hbC)
    (div_neg_of_neg_of_pos hpp hh) (habs cpp ε hppε)
    (habs cpq ε hpq) (habs cqp ε hqp) (habs cqq ε hqq)
  have heqp : (a - cpp) * (yp / h) + (b - cpq) * (yq / h) =
      (a / h - cpp / h) * yp + (b / h - cpq / h) * yq := by ring
  have heqq : (b - h - cqp) * (yp / h) + (d - cqq) * (yq / h) =
      (b / h - 1 - cqp / h) * yp + (d / h - cqq / h) * yq := by
    field_simp
  refine ⟨yp / h, yq / h, heqq.trans hwq, heqp ▸ hwpl, heqp ▸ hwpu, ?_⟩
  rw [abs_div, abs_div, abs_of_pos hh, ← add_div]
  exact div_le_div_of_nonneg_right hnorm hh.le

theorem select_endpoint_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Λ B : E →L[ℝ] E) (p q : E)
    (C ε h : ℝ) (hΛ : Λ.IsPositive) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) (hC : 1 ≤ C) (hε : 0 ≤ ε) (hh : 0 < h)
    (hsmall : 16 * (C + 1) * ε ≤ 1) (hΛbound : ‖Λ‖ ≤ C * h)
    (hBbound : ‖B‖ ≤ ε * h) (hBpp : ⟪B p, p⟫_ℝ < 0) :
    ∃ yp yq : ℝ, let Y := yp • p + yq • q
      let w := Λ Y - B Y - (h * ⟪p, Y⟫_ℝ) • q
      ⟪w, q⟫_ℝ = 1 ∧ -8 * (C + 1) ≤ ⟪w, p⟫_ℝ ∧
        ⟪w, p⟫_ℝ ≤ 0 ∧ ‖Y‖ ≤ 8 * (C + 1) / h := by
  have hbound (T : E →L[ℝ] E) (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      |⟪T v, w⟫_ℝ| ≤ ‖T‖ := by
    calc
      |⟪T v, w⟫_ℝ| ≤ ‖T v‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg w)
      _ = ‖T‖ := by rw [hv, hw, mul_one, mul_one]
  have hsym : ⟪Λ q, p⟫_ℝ = ⟪Λ p, q⟫_ℝ := by
    rw [hΛ.inner_left_eq_inner_right, real_inner_comm]
  obtain ⟨yp, yq, hwq, hwpl, hwpu, hnorm⟩ := select_endpoint_scaled C ε h
    ⟪Λ p, p⟫_ℝ ⟪Λ p, q⟫_ℝ ⟪Λ q, q⟫_ℝ
    ⟪B p, p⟫_ℝ ⟪B q, p⟫_ℝ ⟪B p, q⟫_ℝ ⟪B q, q⟫_ℝ
    hC hε hsmall hh (hΛ.inner_nonneg_left p) (positive_cross_sq_le Λ hΛ p q)
    (hΛ.inner_nonneg_left q)
    ((le_abs_self _).trans ((hbound Λ p p hp hp).trans hΛbound))
    ((hbound Λ p q hp hq).trans hΛbound) hBpp
    ((hbound B p p hp hp).trans hBbound) ((hbound B q p hq hp).trans hBbound)
    ((hbound B p q hp hq).trans hBbound) ((hbound B q q hq hq).trans hBbound)
  have hqp : ⟪q, p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpq
  have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hqq : ⟪q, q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  refine ⟨yp, yq, ?_, ?_, ?_, ?_⟩
  · convert hwq using 1
    simp only [map_add, map_smul, inner_sub_left, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hpq, hpp, hqq]
    ring
  · convert hwpl using 1
    simp only [map_add, map_smul, inner_sub_left, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hsym, hpq, hqp, hpp]
    ring
  · convert hwpu using 1
    simp only [map_add, map_smul, inner_sub_left, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hsym, hpq, hqp, hpp]
    ring
  · calc
      ‖yp • p + yq • q‖ ≤ ‖yp • p‖ + ‖yq • q‖ := norm_add_le _ _
      _ = |yp| + |yq| := by rw [norm_smul, norm_smul, hp, hq]; simp
      _ ≤ 8 * (C + 1) / h := hnorm

end EulerDNSelection

end

section

namespace EulerLagrangian

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The unforced Euler momentum residual, with space-time derivative and the
canonical real gradient. -/
def momentumResidual (u : ℝ × E → E) (p : ℝ × E → ℝ) (z : ℝ × E) : E :=
  fderiv ℝ u z (1, u z) + gradient (fun x => p (z.1, x)) z.2

omit [CompleteSpace E] in
theorem material_derivative (w : ℝ × E → E) (X : ℝ → E) (t : ℝ)
    (U : E) (D : (ℝ × E) →L[ℝ] E)
    (hX : HasDerivAt X U t) (hw : HasFDerivAt w D (t, X t)) :
    HasDerivAt (fun s => w (s, X s)) (D (1, U)) t :=
  hw.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hX)

theorem gradient_add (f g : E → ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  have hs : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  simp only [gradient, hs.fderiv, map_add]

theorem momentum_perturbation (u w : ℝ × E → E) (p q : ℝ × E → ℝ)
    (z : ℝ × E) (Du Dw : (ℝ × E) →L[ℝ] E)
    (hu : HasFDerivAt u Du z) (hw : HasFDerivAt w Dw z)
    (hp : DifferentiableAt ℝ (fun x => p (z.1, x)) z.2)
    (hq : DifferentiableAt ℝ (fun x => q (z.1, x)) z.2) :
    momentumResidual (fun y => u y + w y) (fun y => p y + q y) z =
      momentumResidual u p z + Dw (1, u z) + Du (0, w z) + Dw (0, w z) +
        gradient (fun x => q (z.1, x)) z.2 := by
  have hsplit : ((1 : ℝ), u z + w z) = (1, u z) + (0, w z) := by simp
  have hs : HasFDerivAt (fun y => u y + w y) (Du + Dw) z := hu.add hw
  simp only [momentumResidual, hs.fderiv, hu.fderiv,
    add_apply, hsplit, map_add,
    gradient_add _ _ _ hp hq]
  abel

theorem euler_perturbation_along_flow (u w : ℝ × E → E)
    (p q : ℝ × E → ℝ) (X : ℝ → E) (t : ℝ)
    (Du Dw : (ℝ × E) →L[ℝ] E) (V : E)
    (hX : HasDerivAt X (u (t, X t)) t)
    (hu : HasFDerivAt u Du (t, X t)) (hw : HasFDerivAt w Dw (t, X t))
    (hW : HasDerivAt (fun s => w (s, X s)) V t)
    (hp : DifferentiableAt ℝ (fun x => p (t, x)) (X t))
    (hq : DifferentiableAt ℝ (fun x => q (t, x)) (X t))
    (hparent : momentumResidual u p (t, X t) = 0) :
    momentumResidual (fun y => u y + w y) (fun y => p y + q y) (t, X t) =
      V + Du (0, w (t, X t)) + Dw (0, w (t, X t)) +
        gradient (fun x => q (t, x)) (X t) := by
  have hV := hW.unique (material_derivative w X t _ Dw hX hw)
  rw [momentum_perturbation u w p q (t, X t) Du Dw hu hw hp hq, hparent,
    zero_add, ← hV]

omit [CompleteSpace E] in
theorem deformation_acceleration (F M H : ℝ → E →L[ℝ] E) (t : ℝ)
    (hF : HasDerivAt F ((M t).comp (F t)) t)
    (hM : HasDerivAt M (-((M t).comp (M t)) - H t) t) :
    HasDerivAt (fun s => (M s).comp (F s)) (-((H t).comp (F t))) t := by
  convert hM.clm_comp hF using 1
  ext v
  simp only [add_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply]
  abel

omit [CompleteSpace E] in
theorem derivative_pullback_inverse (f X : E → E) (F : E ≃L[ℝ] E) (x : E)
    (hX : HasFDerivAt X F.toContinuousLinearMap x)
    (hf : DifferentiableAt ℝ f (X x)) :
    fderiv ℝ f (X x) = (fderiv ℝ (f ∘ X) x).comp F.symm.toContinuousLinearMap := by
  rw [(hf.hasFDerivAt.comp x hX).fderiv]
  ext v
  simp

theorem gradient_pullback (f : E → ℝ) (X : E → E) (F : E →L[ℝ] E) (x : E)
    (hX : HasFDerivAt X F x) (hf : DifferentiableAt ℝ f (X x)) :
    gradient (f ∘ X) x = F.adjoint (gradient f (X x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
    (hf.hasFDerivAt.comp x hX).fderiv]
  rfl

theorem gradient_pullback_inverse (f : E → ℝ) (X : E → E) (F : E ≃L[ℝ] E) (x : E)
    (hX : HasFDerivAt X F.toContinuousLinearMap x)
    (hf : DifferentiableAt ℝ f (X x)) :
    gradient f (X x) = F.symm.toContinuousLinearMap.adjoint (gradient (f ∘ X) x) := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, gradient_pullback f X _ x hX hf,
    ContinuousLinearMap.adjoint_inner_left]
  simp

end EulerLagrangian

end

section

namespace EulerVectorCalculus

open EulerSmoothLimit
open scoped ContDiff

/-- The ordinary coordinate derivative, evaluated using the Fréchet derivative. -/
def partialDerivative (f : Space → ℝ) (i : Fin 3) (x : Space) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The three-dimensional curl of a vector potential in standard coordinates. -/
def curl (ψ : Fin 3 → Space → ℝ) (x : Space) : Space :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm
    (fun i => partialDerivative (ψ (i + 2)) (i + 1) x -
      partialDerivative (ψ (i + 1)) (i + 2) x)

@[simp] theorem curl_apply (ψ : Fin 3 → Space → ℝ) (x : Space) (i : Fin 3) :
    curl ψ x i = partialDerivative (ψ (i + 2)) (i + 1) x -
      partialDerivative (ψ (i + 1)) (i + 2) x := rfl

theorem contDiff_partialDerivative (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (partialDerivative f i) := by
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_curl (ψ : Fin 3 → Space → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) :
    ContDiff ℝ ∞ (curl ψ) := by
  apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.contDiff.comp
  exact contDiff_pi.mpr (fun i =>
    (contDiff_partialDerivative _ (hψ _) _).sub (contDiff_partialDerivative _ (hψ _) _))

theorem partialDerivative_comm (f : Space → ℝ) (hf : ContDiff ℝ 2 f)
    (i j : Fin 3) (x : Space) :
    partialDerivative (partialDerivative f i) j x =
      partialDerivative (partialDerivative f j) i x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  have he (a b : Fin 3) : partialDerivative (partialDerivative f a) b x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
    unfold partialDerivative
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [he, he]
  exact (hf.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp)).eq _ _

theorem fderiv_coordinate (f : Space → Space) (x : Space)
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) (v : Space) :
    fderiv ℝ (fun y => f y i) x v = (fderiv ℝ f x v) i := by
  have he : HasFDerivAt (fun y => f y i)
      ((EuclideanSpace.proj i).comp (fderiv ℝ f x)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f x) i).comp x hf.hasFDerivAt
  rw [he.fderiv]
  rfl

theorem divergence_curl (ψ : Fin 3 → Space → ℝ)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (x : Space) : divergence (curl ψ) x = 0 := by
  have hc : DifferentiableAt ℝ (curl ψ) x :=
    ((contDiff_curl ψ hψ).differentiable (by simp)).differentiableAt
  have hp (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
      DifferentiableAt ℝ (partialDerivative f i) x :=
    ((contDiff_partialDerivative f hf i).differentiable (by simp)).differentiableAt
  have he (i : Fin 3) : (fderiv ℝ (curl ψ) x (EuclideanSpace.single i 1)) i =
      partialDerivative (partialDerivative (ψ (i + 2)) (i + 1)) i x -
        partialDerivative (partialDerivative (ψ (i + 1)) (i + 2)) i x := by
    rw [← fderiv_coordinate _ _ hc i]
    simp only [curl_apply]
    have hd : HasFDerivAt
        (fun y => partialDerivative (ψ (i + 2)) (i + 1) y -
          partialDerivative (ψ (i + 1)) (i + 2) y)
        (fderiv ℝ (partialDerivative (ψ (i + 2)) (i + 1)) x -
          fderiv ℝ (partialDerivative (ψ (i + 1)) (i + 2)) x) x :=
      (hp _ (hψ _) _).hasFDerivAt.sub (hp _ (hψ _) _).hasFDerivAt
    rw [hd.fderiv]
    rfl
  rw [divergence_eq_coordinate_sum, Fin.sum_univ_three, he, he, he]
  change partialDerivative (partialDerivative (ψ 2) 1) 0 x -
    partialDerivative (partialDerivative (ψ 1) 2) 0 x +
    (partialDerivative (partialDerivative (ψ 0) 2) 1 x -
    partialDerivative (partialDerivative (ψ 2) 0) 1 x) +
    (partialDerivative (partialDerivative (ψ 1) 0) 2 x -
    partialDerivative (partialDerivative (ψ 0) 1) 2 x) = 0
  rw [partialDerivative_comm (ψ 2) ((hψ 2).of_le ENat.LEInfty.out) 1 0 x,
    partialDerivative_comm (ψ 0) ((hψ 0).of_le ENat.LEInfty.out) 2 1 x,
    partialDerivative_comm (ψ 1) ((hψ 1).of_le ENat.LEInfty.out) 0 2 x]
  ring

theorem tsupport_curl_subset (ψ : Fin 3 → Space → ℝ) (K : Set Space)
    (hK : IsClosed K) (hψ : ∀ i, tsupport (ψ i) ⊆ K) :
    tsupport (curl ψ) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hnot
  have hzero : curl ψ x = 0 := by
    ext i
    have h₁ : x ∉ tsupport (ψ (i + 2)) := fun h => hnot (hψ _ h)
    have h₂ : x ∉ tsupport (ψ (i + 1)) := fun h => hnot (hψ _ h)
    simp [curl_apply, partialDerivative, fderiv_of_notMem_tsupport ℝ h₁,
      fderiv_of_notMem_tsupport ℝ h₂]
  exact hx hzero

theorem hasCompactSupport_curl (ψ : Fin 3 → Space → ℝ) (K : Set Space)
    (hK : IsCompact K) (hψ : ∀ i, tsupport (ψ i) ⊆ K) :
    HasCompactSupport (curl ψ) :=
  hK.of_isClosed_subset (isClosed_tsupport _) (tsupport_curl_subset ψ K hK.isClosed hψ)

theorem partialDerivative_odd_of_even (f : Space → ℝ) (hf : Differentiable ℝ f)
    (heven : ∀ x, f (-x) = f x) (i : Fin 3) (x : Space) :
    partialDerivative f i (-x) = -partialDerivative f i x := by
  have he : (fun y => f (-y)) = f := funext heven
  have hd : HasFDerivAt (fun y => f (-y))
      ((fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ Space)) x :=
    (hf (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  have hv := congrArg (fun A : Space →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) hd.fderiv
  rw [he] at hv
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg] at hv
  exact neg_eq_iff_eq_neg.mp hv.symm

theorem odd_curl_of_even (ψ : Fin 3 → Space → ℝ)
    (hψ : ∀ i, Differentiable ℝ (ψ i)) (heven : ∀ i x, ψ i (-x) = ψ i x) (x : Space) :
    curl ψ (-x) = -curl ψ x := by
  ext i
  simp only [curl_apply, PiLp.neg_apply,
    partialDerivative_odd_of_even _ (hψ _) (heven _) _ _]
  ring

/-- The vector potential `-x × (L x) / 3` in cyclic coordinates. -/
def linearPotential (L : Space →L[ℝ] Space) (i : Fin 3) (x : Space) : ℝ :=
  (-1 / 3 : ℝ) * (x (i + 1) * (L x) (i + 2) - x (i + 2) * (L x) (i + 1))

theorem contDiff_linearPotential (L : Space →L[ℝ] Space) (i : Fin 3) :
    ContDiff ℝ ∞ (linearPotential L i) := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun x : Space => x j) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff
  have hL (j : Fin 3) : ContDiff ℝ ∞ (fun x : Space => L x j) := (hc j).comp L.contDiff
  exact contDiff_const.mul (((hc _).mul (hL _)).sub ((hc _).mul (hL _)))

theorem linearPotential_even (L : Space →L[ℝ] Space) (i : Fin 3) (x : Space) :
    linearPotential L i (-x) = linearPotential L i x := by
  simp [linearPotential, map_neg, PiLp.neg_apply]

theorem partialDerivative_linearPotential (L : Space →L[ℝ] Space) (i j : Fin 3)
    (x : Space) :
    partialDerivative (linearPotential L i) j x =
      -((EuclideanSpace.single j (1 : ℝ) : Space) (i + 1) * (L x) (i + 2) +
        x (i + 1) * (L (EuclideanSpace.single j 1)) (i + 2) -
        ((EuclideanSpace.single j (1 : ℝ) : Space) (i + 2) * (L x) (i + 1) +
        x (i + 2) * (L (EuclideanSpace.single j 1)) (i + 1))) / 3 := by
  have hc (a : Fin 3) := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x a
  have hL (a : Fin 3) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (L x) a).comp x L.hasFDerivAt
  have hd := (((hc (i + 1)).mul (hL (i + 2))).sub
    ((hc (i + 2)).mul (hL (i + 1)))).const_mul (-1 / 3 : ℝ)
  change HasFDerivAt (linearPotential L i) _ x at hd
  unfold partialDerivative
  rw [hd.fderiv]
  simp only [sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, PiLp.proj_apply, smul_eq_mul]
  ring

theorem curl_linearPotential (L : Space →L[ℝ] Space) (x : Space) :
    curl (linearPotential L) x = L x -
      (LinearMap.trace ℝ Space L.toLinearMap / 3) • x := by
  have hx : (∑ j : Fin 3, x j • (EuclideanSpace.single j 1 : Space)) = x := by
    simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hL (i : Fin 3) : (L x) i =
      ∑ j : Fin 3, x j * (L (EuclideanSpace.single j 1)) i := by
    nth_rw 1 [← hx]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [← coordinateTrace_eq_linearTrace]
  ext i
  fin_cases i <;>
    simp [curl_apply, partialDerivative_linearPotential, coordinateTrace,
      Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hL] <;> ring

theorem curl_linearPotential_of_trace_zero (L : Space →L[ℝ] Space)
    (hL : LinearMap.trace ℝ Space L.toLinearMap = 0) (x : Space) :
    curl (linearPotential L) x = L x := by
  rw [curl_linearPotential, hL, zero_div, zero_smul, sub_zero]

theorem curl_congr_nhds (ψ φ : Fin 3 → Space → ℝ) (x : Space)
    (h : ∀ i, ψ i =ᶠ[nhds x] φ i) : curl ψ x = curl φ x := by
  ext i
  simp only [curl_apply, partialDerivative, (h (i + 2)).fderiv_eq,
    (h (i + 1)).fderiv_eq]

/-- A trace-free linear velocity has an odd, smooth, compactly supported,
divergence-free extension from any prescribed ball. -/
theorem compact_solenoidal_extension (L : Space →L[ℝ] Space)
    (hL : LinearMap.trace ℝ Space L.toLinearMap = 0)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ u : Space → Space, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ Metric.closedBall 0 R ∧
      (∀ x, divergence u x = 0) ∧ (∀ x, u (-x) = -u x) ∧
      (∀ x ∈ Metric.ball 0 r, u x = L x) := by
  let χ : ContDiffBump (0 : Space) := ⟨r, R, hr, hrR⟩
  let ψ : Fin 3 → Space → ℝ := fun i x => χ x * linearPotential L i x
  have hψ (i : Fin 3) : ContDiff ℝ ∞ (ψ i) :=
    χ.contDiff.mul (contDiff_linearPotential L i)
  have hsupport (i : Fin 3) : tsupport (ψ i) ⊆ Metric.closedBall 0 R := by
    have hs : tsupport (ψ i) ⊆ tsupport χ := tsupport_mul_subset_left
    exact hs.trans_eq χ.tsupport_eq
  refine ⟨curl ψ, contDiff_curl ψ hψ,
    hasCompactSupport_curl ψ _ (isCompact_closedBall 0 R) hsupport,
    tsupport_curl_subset ψ _ Metric.isClosed_closedBall hsupport,
    divergence_curl ψ hψ, ?_, ?_⟩
  · intro x
    apply odd_curl_of_even ψ (fun i => (hψ i).differentiable (by simp))
    intro i y
    dsimp [ψ]
    rw [χ.neg, linearPotential_even]
  · intro x hx
    have hχ : (χ : Space → ℝ) =ᶠ[nhds x] 1 := χ.eventuallyEq_one_of_mem_ball hx
    have he (i : Fin 3) : ψ i =ᶠ[nhds x] linearPotential L i := by
      filter_upwards [hχ] with y hy
      change χ y * linearPotential L i y = linearPotential L i y
      rw [hy]
      exact one_mul _
    rw [curl_congr_nhds ψ (linearPotential L) x he,
      curl_linearPotential_of_trace_zero L hL]

end EulerVectorCalculus

end

section

namespace EulerGevreyCutoff

open Set Filter Complex MeasureTheory
open scoped Topology ContDiff

/-- Holomorphic function used to estimate the flat real bump by Cauchy's inequality. -/
def complexFlat (z : ℂ) : ℂ := Complex.exp (-z⁻¹)

theorem real_part_inv_lower_bound (x : ℝ) (hx : 0 < x) (z : ℂ)
    (hz : ‖z - (x : ℂ)‖ ≤ x / 2) : 1 / (8 * x) ≤ (z⁻¹).re := by
  have hre : x / 2 ≤ z.re := by
    have h := (Complex.abs_re_le_norm (z - (x : ℂ))).trans hz
    simp only [sub_re, ofReal_re] at h
    have := (abs_le.mp h).1
    linarith
  have hn : ‖z‖ ≤ 2 * x := by
    calc
      ‖z‖ = ‖(z - (x : ℂ)) + (x : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
      _ ≤ x / 2 + x := by simpa [Complex.norm_real, abs_of_pos hx] using add_le_add_right hz x
      _ ≤ 2 * x := by linarith
  have hzn : z ≠ 0 := by intro h; simp [h] at hre; linarith
  have hden : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzn)
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  apply (div_le_div_iff₀ (by positivity : 0 < 8 * x) hden).2
  have hsq : ‖z‖ ^ 2 ≤ (2 * x) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z) hn 2
  nlinarith

theorem complexFlat_differentiableAt {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ complexFlat z :=
  Complex.differentiableAt_exp.comp z (differentiableAt_id.inv hz).neg

theorem complexFlat_disc_bound (x : ℝ) (hx : 0 < x) (z : ℂ)
    (hz : ‖z - (x : ℂ)‖ ≤ x / 2) :
    ‖complexFlat z‖ ≤ Real.exp (-(1 / (8 * x))) := by
  rw [complexFlat, Complex.norm_exp, neg_re]
  exact Real.exp_le_exp.mpr (neg_le_neg (real_part_inv_lower_bound x hx z hz))

theorem factorial_decay (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    t ^ n * Real.exp (-t) ≤ n.factorial := by
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp t ht n)
  calc
    t ^ n * Real.exp (-t) ≤ (Real.exp t * n.factorial) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = n.factorial := by rw [Real.exp_neg]; field_simp

theorem complexFlat_gevrey_bound (n : ℕ) (x : ℝ) (hx : 0 < x) :
    ‖iteratedDeriv n complexFlat (x : ℂ)‖ ≤ (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 := by
  have hr : 0 < x / 2 := by positivity
  have hfd : DifferentiableOn ℂ complexFlat (Metric.closedBall (x : ℂ) (x / 2)) := by
    intro z hz
    have hd : ‖z - (x : ℂ)‖ ≤ x / 2 := by simpa [dist_eq_norm] using hz
    have hn : z ≠ 0 := by
      intro h
      simp [h, Complex.norm_real, abs_of_pos hx] at hd
      linarith
    exact (complexFlat_differentiableAt hn).differentiableWithinAt
  have hfc : DiffContOnCl ℂ complexFlat (Metric.ball (x : ℂ) (x / 2)) :=
    (hfd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hfc
    (fun z hz => complexFlat_disc_bound x hx z (by
      exact le_of_eq (by simpa only [Metric.mem_sphere, dist_eq_norm] using hz)))
  let t : ℝ := 1 / (8 * x)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hi : (x / 2)⁻¹ = 16 * t := by dsimp [t]; field_simp; ring
  have he : (n.factorial : ℝ) * Real.exp (-t) / (x / 2) ^ n =
      (16 : ℝ) ^ n * n.factorial * (t ^ n * Real.exp (-t)) := by
    rw [div_eq_mul_inv, ← inv_pow, hi, mul_pow]
    ring
  change ‖iteratedDeriv n complexFlat (x : ℂ)‖ ≤ _
  calc
    ‖iteratedDeriv n complexFlat (x : ℂ)‖ ≤
        n.factorial * Real.exp (-t) / (x / 2) ^ n := hc
    _ = (16 : ℝ) ^ n * n.factorial * (t ^ n * Real.exp (-t)) := he
    _ ≤ (16 : ℝ) ^ n * n.factorial * n.factorial :=
      mul_le_mul_of_nonneg_left (factorial_decay n t ht) (by positivity)
    _ = (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 := by ring

theorem iteratedDeriv_real_restriction (f : ℂ → ℂ) (s : Set ℂ) (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) (n : ℕ) (x : ℝ) (hx : (x : ℂ) ∈ s) :
    iteratedDeriv n (fun t : ℝ => (f (t : ℂ)).re) x =
      (iteratedDeriv n f (x : ℂ)).re := by
  have hc : ContDiffOn ℂ n f s := hf.contDiffOn hs
  have hr : ContDiffOn ℝ n f s := hc.restrict_scalars ℝ
  have hsR : IsOpen (Complex.ofRealCLM ⁻¹' s) := hs.preimage Complex.ofRealCLM.continuous
  have he := Complex.ofRealCLM.iteratedFDerivWithin_comp_right hr hs.uniqueDiffOn
    hsR.uniqueDiffOn hx (le_refl (n : ℕ∞ω))
  rw [iteratedFDerivWithin_of_isOpen n hsR hx] at he
  simp only [Complex.ofRealCLM_apply] at he
  rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) n hs hx] at he
  have hca : ContDiffAt ℂ n f (x : ℂ) := (hc _ hx).contDiffAt (hs.mem_nhds hx)
  have hra : ContDiffAt ℝ n (f ∘ Complex.ofRealCLM) x :=
    (hca.restrict_scalars ℝ).comp_continuousLinearMap Complex.ofRealCLM
  have hre := Complex.reCLM.iteratedFDeriv_comp_left hra (le_refl (n : ℕ∞ω))
  change (iteratedFDeriv ℝ n (Complex.reCLM ∘ (f ∘ Complex.ofRealCLM)) x)
    (fun _ => 1) = ((iteratedFDeriv ℂ n f (x : ℂ)) (fun _ => 1)).re
  rw [hre, he, ← hca.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
  simp

theorem polynomial_glue_flat (p : Polynomial ℝ) (n : ℕ) (x : ℝ) (hx : x ≤ 0) :
    iteratedDeriv n (fun y => p.eval y⁻¹ * expNegInvGlue y) x = 0 := by
  induction n generalizing p with
  | zero => simp [expNegInvGlue.zero_of_nonpos hx]
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun y => p.eval y⁻¹ * expNegInvGlue y) =
        fun y => (Polynomial.X ^ 2 * (p - p.derivative)).eval y⁻¹ * expNegInvGlue y :=
      funext (fun y => (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p y).deriv)
    rw [hd]
    exact ih _

theorem expNegInvGlue_gevrey_bound (n : ℕ) (x : ℝ) :
    |iteratedDeriv n expNegInvGlue x| ≤ (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 := by
  by_cases hx : x ≤ 0
  · have hz : iteratedDeriv n expNegInvGlue x = 0 := by
      simpa using polynomial_glue_flat 1 n x hx
    rw [hz, abs_zero]
    positivity
  have hx : 0 < x := lt_of_not_ge hx
  have hs : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hd : DifferentiableOn ℂ complexFlat ({0}ᶜ : Set ℂ) :=
    fun z hz => (complexFlat_differentiableAt hz).differentiableWithinAt
  have hr := iteratedDeriv_real_restriction complexFlat _ hs hd n x (by simpa using hx.ne')
  have hg : expNegInvGlue =ᶠ[nhds x] (fun t : ℝ => (complexFlat (t : ℂ)).re) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [expNegInvGlue, hy.not_ge, complexFlat, ← Complex.ofReal_inv,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  rw [hg.iteratedDeriv_eq n, hr]
  exact (Complex.abs_re_le_norm _).trans (complexFlat_gevrey_bound n x hx)

/-- Nonnegative even smooth bump supported on the unit interval. -/
def rawBump (x : ℝ) : ℝ := expNegInvGlue (x + 1) * expNegInvGlue (1 - x)

theorem rawBump_contDiff : ContDiff ℝ ∞ rawBump := by
  exact (expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem rawBump_nonneg (x : ℝ) : 0 ≤ rawBump x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem rawBump_even (x : ℝ) : rawBump (-x) = rawBump x := by
  simp only [rawBump, neg_add_eq_sub, sub_neg_eq_add]
  rw [add_comm (1 : ℝ) x, mul_comm]

theorem rawBump_pos_zero : 0 < rawBump 0 := by
  apply mul_pos <;> apply expNegInvGlue.pos_of_pos <;> norm_num

theorem rawBump_support : tsupport rawBump ⊆ Icc (-1 : ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor
  · by_contra h
    have hz := expNegInvGlue.zero_of_nonpos (show x + 1 ≤ 0 by linarith)
    exact hx (by simp [rawBump, hz])
  · by_contra h
    have hz := expNegInvGlue.zero_of_nonpos (show 1 - x ≤ 0 by linarith)
    exact hx (by simp [rawBump, hz])

theorem rawBump_compactSupport : HasCompactSupport rawBump :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) rawBump_support

theorem rawBump_gevrey_bound (n : ℕ) (x : ℝ) :
    |iteratedDeriv n rawBump x| ≤ 3 * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 := by
  let f : ℝ → ℝ := fun y => expNegInvGlue (y + 1)
  let g : ℝ → ℝ := fun y => expNegInvGlue (1 - y)
  have hf : ContDiff ℝ ∞ f := expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)
  have hg : ContDiff ℝ ∞ g := expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hb₁ (k : ℕ) : |iteratedDeriv k f x| ≤ 1 * EulerGevrey.majorant 16 0 k := by
    simpa [f, EulerGevrey.majorant, iteratedDeriv_comp_add_const] using
      expNegInvGlue_gevrey_bound k (x + 1)
  have hb₂ (k : ℕ) : |iteratedDeriv k g x| ≤ 1 * EulerGevrey.majorant 16 0 k := by
    simpa [g, EulerGevrey.majorant, iteratedDeriv_comp_const_sub, abs_mul, abs_pow] using
      expNegInvGlue_gevrey_bound k (1 - x)
  have hp := EulerGevrey.sequence_product_majorant 16 1 1 (by norm_num) (by norm_num)
    (by norm_num) 0 0 (fun k => iteratedDeriv k f x) (fun k => iteratedDeriv k g x) hb₁ hb₂ n
  have hmul : rawBump = f * g := rfl
  rw [hmul, iteratedDeriv_mul (hf.contDiffAt.of_le ENat.LEInfty.out) (hg.contDiffAt.of_le ENat.LEInfty.out)]
  simpa [EulerGevrey.majorant, mul_assoc] using hp

/-- Positive integral used to normalize the smooth transition. -/
def bumpMass : ℝ := ∫ t in (-1 : ℝ)..1, rawBump t

theorem bumpMass_pos : 0 < bumpMass := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (rawBump_contDiff.continuous.intervalIntegrable _ _)
  · intro x hx
    apply mul_pos <;> apply expNegInvGlue.pos_of_pos <;> linarith [hx.1, hx.2]
  · norm_num

/-- Smooth monotone transition from zero to one, with explicit Gevrey bounds. -/
def transition (x : ℝ) : ℝ := (∫ t in (-1 : ℝ)..x, rawBump t) / bumpMass

theorem transition_hasDerivAt (x : ℝ) :
    HasDerivAt transition (rawBump x / bumpMass) x := by
  have hc := rawBump_contDiff.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const bumpMass

theorem transition_deriv : deriv transition = fun x => rawBump x / bumpMass :=
  funext (fun x => (transition_hasDerivAt x).deriv)

theorem transition_contDiff : ContDiff ℝ ∞ transition := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun x => (transition_hasDerivAt x).differentiableAt,
    transition_deriv ▸ rawBump_contDiff.div_const bumpMass⟩

theorem rawBump_eq_zero_of_le (x : ℝ) (hx : x ≤ -1) : rawBump x = 0 := by
  simp [rawBump, expNegInvGlue.zero_of_nonpos (show x + 1 ≤ 0 by linarith)]

theorem rawBump_eq_zero_of_ge (x : ℝ) (hx : 1 ≤ x) : rawBump x = 0 := by
  simp [rawBump, expNegInvGlue.zero_of_nonpos (show 1 - x ≤ 0 by linarith)]

theorem transition_zero_of_le (x : ℝ) (hx : x ≤ -1) : transition x = 0 := by
  have hi : (∫ t in x..(-1 : ℝ), rawBump t) = 0 := by
    calc
      _ = ∫ t in x..(-1 : ℝ), (0 : ℝ) := intervalIntegral.integral_congr (fun t ht =>
        rawBump_eq_zero_of_le t (((uIcc_of_le hx) ▸ ht).2))
      _ = 0 := by simp
  unfold transition
  rw [intervalIntegral.integral_symm, hi]
  simp

theorem transition_one_of_ge (x : ℝ) (hx : 1 ≤ x) : transition x = 1 := by
  have hi : (∫ t in (1 : ℝ)..x, rawBump t) = 0 := by
    calc
      _ = ∫ t in (1 : ℝ)..x, (0 : ℝ) := intervalIntegral.integral_congr (fun t ht =>
        rawBump_eq_zero_of_ge t (((uIcc_of_le hx) ▸ ht).1))
      _ = 0 := by simp
  unfold transition
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (rawBump_contDiff.continuous.intervalIntegrable (-1) 1)
    (rawBump_contDiff.continuous.intervalIntegrable 1 x), hi, add_zero]
  exact div_self bumpMass_pos.ne'

theorem transition_monotone : Monotone transition := by
  apply monotone_of_deriv_nonneg (fun x => (transition_hasDerivAt x).differentiableAt)
  intro x
  rw [transition_deriv]
  exact div_nonneg (rawBump_nonneg x) bumpMass_pos.le

theorem transition_mem_unitInterval (x : ℝ) : transition x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · by_cases hx : x ≤ -1
    · rw [transition_zero_of_le x hx]
    · have h := transition_monotone (le_of_lt (lt_of_not_ge hx))
      rwa [transition_zero_of_le (-1) le_rfl] at h
  · by_cases hx : 1 ≤ x
    · rw [transition_one_of_ge x hx]
    · have h := transition_monotone (le_of_lt (lt_of_not_ge hx))
      rwa [transition_one_of_ge 1 le_rfl] at h

theorem transition_gevrey_bound (n : ℕ) (x : ℝ) :
    |iteratedDeriv n transition x| ≤
      (1 + 3 / bumpMass) * (16 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 := by
  have hm := bumpMass_pos
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    rw [abs_of_nonneg (transition_mem_unitInterval x).1]
    have h := (transition_mem_unitInterval x).2
    have : 0 < 3 / bumpMass := div_pos (by norm_num) bumpMass_pos
    linarith
  | succ n =>
    rw [iteratedDeriv_succ', transition_deriv]
    have he : (fun x => rawBump x / bumpMass) = fun x => rawBump x * bumpMass⁻¹ := by
      funext x
      rw [div_eq_mul_inv]
    rw [he, iteratedDeriv_mul_const_field, abs_mul, abs_inv, abs_of_pos bumpMass_pos]
    have hb := mul_le_mul_of_nonneg_right (rawBump_gevrey_bound n x) (inv_nonneg.mpr bumpMass_pos.le)
    have hp : (16 : ℝ) ^ n ≤ 16 ^ (n + 1) := by gcongr <;> norm_num
    have hf : (n.factorial : ℝ) ^ 2 ≤ ((n + 1).factorial : ℝ) ^ 2 := by
      gcongr
      omega
    have hA : 3 * bumpMass⁻¹ ≤ 1 + 3 / bumpMass := by rw [div_eq_mul_inv]; linarith
    calc
      _ ≤ (3 * 16 ^ n * (n.factorial : ℝ) ^ 2) * bumpMass⁻¹ := hb
      _ = (3 * bumpMass⁻¹) * 16 ^ n * (n.factorial : ℝ) ^ 2 := by ring
      _ ≤ (1 + 3 / bumpMass) * 16 ^ (n + 1) * ((n + 1).factorial : ℝ) ^ 2 := by
        gcongr


end EulerGevreyCutoff

end

section

namespace EulerGevreyFunctions

open EulerGevreyCutoff EulerGevrey
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem product_bound (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (R A B : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb₁ : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ A * majorant R 0 n)
    (hb₂ : ∀ n x, ‖iteratedFDeriv ℝ n g x‖ ≤ B * majorant R 0 n)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ (3 * A * B) * majorant R 0 n := by
  have hp := sequence_product_majorant R A B hR hA hB 0 0
    (fun k => ‖iteratedFDeriv ℝ k f x‖) (fun k => ‖iteratedFDeriv ℝ k g x‖)
    (fun k => by simpa only [abs_norm] using hb₁ k x)
    (fun k => by simpa only [abs_norm] using hb₂ k x) n
  exact (norm_iteratedFDeriv_mul_le hf hg x ENat.LEInfty.out).trans
    ((le_abs_self _).trans (by simpa using hp))

theorem linear_composition_bound (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] ℝ) (R A C : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (_hC : 0 ≤ C)
    (hL : ‖L‖ ≤ C) (hb : ∀ n x, |iteratedDeriv n f x| ≤ A * majorant R 0 n)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ A * majorant (R * C) 0 n := by
  rw [L.iteratedFDeriv_comp_right hf x ENat.LEInfty.out]
  have hnorm := (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hnorm
  calc
    _ ≤ |iteratedDeriv n f (L x)| * ‖L‖ ^ n := hnorm
    _ ≤ (A * majorant R 0 n) * C ^ n :=
      mul_le_mul (hb n (L x)) (pow_le_pow_left₀ (norm_nonneg _) hL n)
        (pow_nonneg (norm_nonneg _) n) (mul_nonneg hA (majorant_nonneg R hR 0 n))
    _ = A * majorant (R * C) 0 n := by simp [majorant, mul_pow]; ring

theorem affine_composition_bound (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] ℝ) (a R A C : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hL : ‖L‖ ≤ C) (hb : ∀ n x, |iteratedDeriv n f x| ≤ A * majorant R 0 n)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => f (L y + a)) x‖ ≤ A * majorant (R * C) 0 n := by
  exact linear_composition_bound (fun t => f (t + a))
    (hf.comp (contDiff_id.add contDiff_const)) L R A C hR hA hC hL
    (fun k y => by simpa only [iteratedDeriv_comp_add_const] using hb k (y + a)) n x

theorem finite_product_bound {ι : Type*} [DecidableEq ι] (u : Finset ι)
    (f : ι → E → ℝ) (hf : ∀ i ∈ u, ContDiff ℝ ∞ (f i))
    (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hb : ∀ i ∈ u, ∀ n x, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ A * majorant R 0 n)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => ∏ i ∈ u, f i y) x‖ ≤
      (3 * A) ^ u.card * majorant R 0 n := by
  induction u using Finset.induction_on generalizing n x with
  | empty =>
    cases n with
    | zero => simp [majorant]
    | succ n => simp [iteratedFDeriv_succ_const, majorant_nonneg R hR]
  | @insert i u hi ih =>
    have hfu : ∀ j ∈ u, ContDiff ℝ ∞ (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hbu : ∀ j ∈ u, ∀ n x, ‖iteratedFDeriv ℝ n (f j) x‖ ≤ A * majorant R 0 n :=
      fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have he : (fun y => ∏ j ∈ insert i u, f j y) =
        fun y => f i y * ∏ j ∈ u, f j y := by
      funext y
      rw [Finset.prod_insert hi]
    rw [he, Finset.card_insert_of_notMem hi]
    have hp := product_bound (f i) (fun y => ∏ j ∈ u, f j y)
      (hf i (Finset.mem_insert_self _ _)) (contDiff_prod hfu)
      R A ((3 * A) ^ u.card) hR hA (by positivity)
      (hb i (Finset.mem_insert_self _ _)) (fun k y => ih hfu hbu k y) n x
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hp

end EulerGevreyFunctions

end

section

namespace EulerGevreyInverse

open EulerGevrey Finset
open scoped ContDiff

theorem reciprocal_derivative_recurrence (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hnz : ∀ x, f x ≠ 0) (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) (fun y => (f y)⁻¹) x = -(f x)⁻¹ *
      ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℝ) *
        iteratedDeriv (k + 1) f x * iteratedDeriv (n + 1 - (k + 1)) (fun y => (f y)⁻¹) x := by
  have hi : ContDiff ℝ ∞ (fun y => (f y)⁻¹) := hf.inv hnz
  have he : (fun y => f y * (f y)⁻¹) = fun _ => (1 : ℝ) := by
    funext y
    exact mul_inv_cancel₀ (hnz y)
  have hp := congrArg (fun g : ℝ → ℝ => iteratedDeriv (n + 1) g x) he
  have hmul : (fun y => f y * (f y)⁻¹) = f * (fun y => (f y)⁻¹) := rfl
  rw [hmul] at hp
  rw [iteratedDeriv_mul (hf.contDiffAt.of_le ENat.LEInfty.out) (hi.contDiffAt.of_le ENat.LEInfty.out),
    sum_range_succ'] at hp
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
    Nat.sub_zero, iteratedDeriv_const, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    ↓reduceIte] at hp
  have h := congrArg (fun z : ℝ => (f x)⁻¹ * z) hp
  field_simp [hnz x] at h ⊢
  nlinarith

theorem reciprocal_gevrey_shift (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hnz : ∀ x, f x ≠ 0) (A Rc R : ℝ) (hA : 1 ≤ A) (hRc : 0 ≤ Rc)
    (hR : 2 * A * (Rc + 1) ≤ R)
    (hb : ∀ x, |(f x)⁻¹| ≤ A)
    (hc : ∀ n x, |iteratedDeriv (n + 1) f x| ≤ majorant Rc 0 (n + 1))
    (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (fun y => (f y)⁻¹) x| ≤ majorant R 1 n := by
  have hA0 : 0 ≤ A := by linarith
  have hR0 : 0 ≤ R := by nlinarith
  apply triangular_inverse_majorant A Rc R hA hRc hR 0
    (fun n => if n = 0 then 1 else 0)
    (fun n => |iteratedDeriv n (fun y => (f y)⁻¹) x|) _ _ n
  · intro k
    split_ifs with hk
    · subst k
      simp [majorant]
    · exact majorant_nonneg R hR0 0 k
  · intro k
    cases k with
    | zero => simpa using hb x
    | succ k =>
      rw [reciprocal_derivative_recurrence f hf hnz k x, abs_mul, abs_neg]
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
      apply mul_le_mul (hb x) _ (abs_nonneg _) hA0
      calc
        _ ≤ ∑ j ∈ range (k + 1), |((k + 1).choose (j + 1) : ℝ) *
            iteratedDeriv (j + 1) f x *
            iteratedDeriv (k + 1 - (j + 1)) (fun y => (f y)⁻¹) x| := abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply sum_le_sum
          intro j _
          have hj : (0 : ℝ) ≤ (k + 1).choose (j + 1) := by positivity
          have h := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hc j x) hj)
            (abs_nonneg (iteratedDeriv (k + 1 - (j + 1)) (fun y => (f y)⁻¹) x))
          simpa only [abs_mul, abs_of_nonneg hj, majorant, Nat.add_zero, mul_assoc] using h

theorem shift_one_bound (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    majorant R 1 n ≤ R * majorant (4 * R) 0 n := by
  have hnat : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      omega
  have hn : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hnat
  have hs : ((n : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ n := by
    calc
      _ ≤ ((2 : ℝ) ^ n) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  simp only [majorant, Nat.add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_pow, pow_succ]
  have hp := mul_le_mul_of_nonneg_right hs
    (mul_nonneg (pow_nonneg hR n) (mul_nonneg hR (sq_nonneg (n.factorial : ℝ))))
  nlinarith

theorem reciprocal_gevrey (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hnz : ∀ x, f x ≠ 0) (A Rc R : ℝ) (hA : 1 ≤ A) (hRc : 0 ≤ Rc)
    (hR : 2 * A * (Rc + 1) ≤ R)
    (hb : ∀ x, |(f x)⁻¹| ≤ A)
    (hc : ∀ n x, |iteratedDeriv (n + 1) f x| ≤ majorant Rc 0 (n + 1))
    (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (fun y => (f y)⁻¹) x| ≤ R * majorant (4 * R) 0 n := by
  have hR0 : 0 ≤ R := by nlinarith
  exact (reciprocal_gevrey_shift f hf hnz A Rc R hA hRc hR hb hc n x).trans
    (shift_one_bound R hR0 n)

end EulerGevreyInverse

end

section

namespace EulerSpatialCutoffs

open EulerGevrey EulerGevreyCutoff EulerGevreyFunctions EulerSmoothLimit
open scoped ContDiff
open Set

/-- The even one-dimensional bump normalized to have value one at the origin. -/
def normalizedBump (t : ℝ) : ℝ := rawBump t / rawBump 0

theorem normalizedBump_contDiff : ContDiff ℝ ∞ normalizedBump :=
  rawBump_contDiff.div_const _

theorem normalizedBump_zero : normalizedBump 0 = 1 :=
  div_self rawBump_pos_zero.ne'

theorem normalizedBump_even (t : ℝ) : normalizedBump (-t) = normalizedBump t := by
  simp only [normalizedBump, rawBump_even]

theorem normalizedBump_nonneg (t : ℝ) : 0 ≤ normalizedBump t :=
  div_nonneg (rawBump_nonneg t) rawBump_pos_zero.le

theorem normalizedBump_gevrey (n : ℕ) (t : ℝ) :
    |iteratedDeriv n normalizedBump t| ≤ (3 / rawBump 0) * majorant 16 0 n := by
  have he : normalizedBump = fun x => rawBump x * (rawBump 0)⁻¹ := by
    funext x
    simp [normalizedBump, div_eq_mul_inv]
  rw [he, iteratedDeriv_mul_const_field, abs_mul, abs_inv, abs_of_pos rawBump_pos_zero]
  have h := mul_le_mul_of_nonneg_right (rawBump_gevrey_bound n t)
    (inv_nonneg.mpr rawBump_pos_zero.le)
  simpa [majorant, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

/-- A plateau on the unit interval with support inside the interval of radius nine eighths. -/
def outerWindow (t : ℝ) : ℝ := transition (17 + 16 * t) * transition (17 - 16 * t)

theorem outerWindow_contDiff : ContDiff ℝ ∞ outerWindow :=
  (transition_contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
    (transition_contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem outerWindow_even (t : ℝ) : outerWindow (-t) = outerWindow t := by
  simp [outerWindow, sub_eq_add_neg, mul_comm]

theorem outerWindow_one (t : ℝ) (ht : |t| ≤ 1) : outerWindow t = 1 := by
  have ht' := abs_le.mp ht
  simp [outerWindow, transition_one_of_ge _ (show 1 ≤ 17 + 16 * t by linarith),
    transition_one_of_ge _ (show 1 ≤ 17 - 16 * t by linarith)]

theorem outerWindow_zero (t : ℝ) (ht : 9 / 8 ≤ |t|) : outerWindow t = 0 := by
  rcases le_abs.mp ht with h | h
  · simp [outerWindow, transition_zero_of_le _ (show 17 - 16 * t ≤ -1 by linarith)]
  · simp [outerWindow, transition_zero_of_le _ (show 17 + 16 * t ≤ -1 by linarith)]

theorem outerWindow_gevrey (n : ℕ) (t : ℝ) :
    |iteratedDeriv n outerWindow t| ≤
      (3 * (1 + 3 / bumpMass) ^ 2) * majorant 256 0 n := by
  let L : ℝ →L[ℝ] ℝ := (16 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hn : ‖L‖ ≤ 16 := by
    apply L.opNorm_le_bound (by norm_num)
    intro y
    simp [L, norm_mul]
  have hmass := bumpMass_pos
  have hb : ∀ n t, |iteratedDeriv n transition t| ≤ (1 + 3 / bumpMass) * majorant 16 0 n :=
    fun n t => by simpa [majorant, mul_assoc] using transition_gevrey_bound n t
  have hp := affine_composition_bound transition transition_contDiff L 17 16
    (1 + 3 / bumpMass) 16 (by norm_num) (by positivity) (by norm_num) hn hb
  have hm := affine_composition_bound transition transition_contDiff (-L) 17 16
    (1 + 3 / bumpMass) 16 (by norm_num) (by positivity) (by norm_num)
    (by simpa using hn) hb
  have hf : ContDiff ℝ ∞ (fun y : ℝ => transition (L y + 17)) :=
    transition_contDiff.comp (L.contDiff.add contDiff_const)
  have hg : ContDiff ℝ ∞ (fun y : ℝ => transition ((-L) y + 17)) :=
    transition_contDiff.comp ((-L).contDiff.add contDiff_const)
  have h := product_bound _ _ hf hg 256 (1 + 3 / bumpMass) (1 + 3 / bumpMass)
    (by norm_num) (by positivity) (by positivity) (by norm_num at hp; exact hp)
    (by norm_num at hm; exact hm) n t
  have he : outerWindow = (fun y => transition (L y + 17) * transition ((-L) y + 17)) := by
    funext y
    simp [outerWindow, L, sub_eq_add_neg, add_comm]
  rw [he]
  simpa [L, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    Real.norm_eq_abs, sub_eq_add_neg, add_comm, pow_two, mul_assoc] using h

/-- Product of three copies of a scalar profile at a common coordinate scale. -/
def tensorCutoff (g : ℝ → ℝ) (a : ℝ) (x : Space) : ℝ := ∏ i : Fin 3, g (a * x i)

theorem tensorCutoff_contDiff (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ContDiff ℝ ∞ (tensorCutoff g a) := by
  apply contDiff_prod
  intro i _
  have hc : ContDiff ℝ ∞ (fun y : Space => y i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  exact hg.comp (contDiff_const.mul hc)

theorem tensorCutoff_even (g : ℝ → ℝ) (hg : ∀ t, g (-t) = g t) (a : ℝ) (x : Space) :
    tensorCutoff g a (-x) = tensorCutoff g a x := by
  simp [tensorCutoff, hg]

theorem tensorCutoff_gevrey (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (a R A : ℝ) (ha : 0 ≤ a) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hb : ∀ n t, |iteratedDeriv n g t| ≤ A * majorant R 0 n)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (tensorCutoff g a) x‖ ≤ (3 * A) ^ 3 * majorant (R * a) 0 n := by
  have hL (i : Fin 3) : ‖(a • EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖ ≤ a := by
    apply (a • EuclideanSpace.proj i : Space →L[ℝ] ℝ).opNorm_le_bound ha
    intro y
    simpa [Real.norm_eq_abs, abs_of_nonneg ha] using
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) ha
  have hi (i : Fin 3) := linear_composition_bound g hg (a • EuclideanSpace.proj i)
    R A a hR hA ha (hL i) hb
  have h := finite_product_bound (Finset.univ : Finset (Fin 3))
    (fun i (y : Space) => g (a * y i))
    (fun i _ => hg.comp (contDiff_const.mul
      (show ContDiff ℝ ∞ (fun y : Space => y i) from
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff)))
    (R * a) A (mul_nonneg hR ha) hA (fun i _ k y => by
      simpa only [Function.comp_def, smul_apply, smul_eq_mul, PiLp.proj_apply] using hi i k y) n x
  have he : tensorCutoff g a = (fun y : Space => ∏ i : Fin 3, g (a * y i)) := rfl
  rw [he]
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- Inner spatial cutoff used to localize the leading oscillatory packet. -/
def innerCutoff : Space → ℝ := tensorCutoff normalizedBump 4

/-- Outer plateau used by the compactly supported mean correction. -/
def outerCutoff : Space → ℝ := tensorCutoff outerWindow 1

theorem innerCutoff_contDiff : ContDiff ℝ ∞ innerCutoff :=
  tensorCutoff_contDiff _ normalizedBump_contDiff _

theorem outerCutoff_contDiff : ContDiff ℝ ∞ outerCutoff :=
  tensorCutoff_contDiff _ outerWindow_contDiff _

theorem innerCutoff_even (x : Space) : innerCutoff (-x) = innerCutoff x :=
  tensorCutoff_even _ normalizedBump_even _ _

theorem outerCutoff_even (x : Space) : outerCutoff (-x) = outerCutoff x :=
  tensorCutoff_even _ outerWindow_even _ _

theorem innerCutoff_nonneg (x : Space) : 0 ≤ innerCutoff x := by
  unfold innerCutoff tensorCutoff
  exact Finset.prod_nonneg (fun i _ => normalizedBump_nonneg _)

theorem innerCutoff_zero : innerCutoff 0 = 1 := by
  simp [innerCutoff, tensorCutoff, normalizedBump_zero]

theorem outerCutoff_one (x : Space) (hx : ‖x‖ ≤ 1) : outerCutoff x = 1 := by
  unfold outerCutoff tensorCutoff
  apply Finset.prod_eq_one
  intro i _
  apply outerWindow_one
  simpa only [one_mul, ← Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx

theorem innerCutoff_gevrey (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n innerCutoff x‖ ≤
      (9 / rawBump 0) ^ 3 * majorant 64 0 n := by
  have hpos := rawBump_pos_zero
  have h := tensorCutoff_gevrey _ normalizedBump_contDiff 4 16 (3 / rawBump 0)
    (by norm_num) (by norm_num) (by positivity) normalizedBump_gevrey n x
  simpa only [innerCutoff, show (16 : ℝ) * 4 = 64 by norm_num,
    show (3 : ℝ) * (3 / rawBump 0) = 9 / rawBump 0 by ring] using h

theorem outerCutoff_gevrey (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n outerCutoff x‖ ≤
      (9 * (1 + 3 / bumpMass) ^ 2) ^ 3 * majorant 256 0 n := by
  have h := tensorCutoff_gevrey _ outerWindow_contDiff 1 256 (3 * (1 + 3 / bumpMass) ^ 2)
    (by norm_num) (by norm_num) (by positivity) outerWindow_gevrey n x
  simpa only [outerCutoff, mul_one,
    show (3 : ℝ) * (3 * (1 + 3 / bumpMass) ^ 2) = 9 * (1 + 3 / bumpMass) ^ 2 by ring] using h


theorem cube_closed (r : ℝ) : IsClosed (({x : Space | ∀ i, |x i| ≤ r})) := by
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro i
  exact isClosed_le ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.abs) continuous_const

theorem norm_sq_le_of_mem_cube (r : ℝ) (hr : 0 ≤ r) (x : Space) (hx : x ∈ ({x : Space | ∀ i, |x i| ≤ r})) :
    ‖x‖ ^ 2 ≤ 3 * r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, r ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := (sq_le_sq₀ (abs_nonneg (x i)) hr).2 (hx i)
      simpa only [sq_abs] using h
    _ = _ := by simp

theorem tensorCutoff_support (g : ℝ → ℝ) (a b : ℝ) (ha : 0 < a)
    (hg : ∀ t, g t ≠ 0 → |t| ≤ b) :
    tsupport (tensorCutoff g a) ⊆ ({x : Space | ∀ i, |x i| ≤ b / a}) := by
  apply closure_minimal _ (cube_closed _)
  intro x hx i
  have hgx : g (a * x i) ≠ 0 := by
    exact (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ _)
  have h := hg (a * x i) hgx
  rw [abs_mul, abs_of_pos ha] at h
  exact (le_div_iff₀ ha).2 (by nlinarith)

theorem innerCutoff_support : tsupport innerCutoff ⊆ Metric.ball (0 : Space) (1 / 2) := by
  have hs := tensorCutoff_support normalizedBump 4 1 (by norm_num) (fun t ht => by
    have hraw : rawBump t ≠ 0 := fun h => ht (by simp [normalizedBump, h])
    exact abs_le.mpr (rawBump_support (subset_tsupport _ hraw)))
  intro x hx
  have hn := norm_sq_le_of_mem_cube (1 / 4) (by norm_num) x (hs hx)
  rw [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg x]

theorem outerCutoff_support : tsupport outerCutoff ⊆ Metric.closedBall (0 : Space) 2 := by
  have hs := tensorCutoff_support outerWindow 1 (9 / 8) (by norm_num) (fun t ht => by
    by_contra h
    exact ht (outerWindow_zero t (le_of_lt (lt_of_not_ge h))))
  intro x hx
  have hc : x ∈ ({x : Space | ∀ i, |x i| ≤ 9 / 8}) := by simpa using hs hx
  have hn := norm_sq_le_of_mem_cube (9 / 8) (by norm_num) x hc
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg x]

theorem innerCutoff_compactSupport : HasCompactSupport innerCutoff := by
  apply (isCompact_closedBall (0 : Space) (1 / 2)).of_isClosed_subset (isClosed_tsupport _)
  exact innerCutoff_support.trans Metric.ball_subset_closedBall

theorem outerCutoff_compactSupport : HasCompactSupport outerCutoff :=
  (isCompact_closedBall (0 : Space) 2).of_isClosed_subset (isClosed_tsupport _) outerCutoff_support

end EulerSpatialCutoffs

end

section

namespace EulerPeriodicProfile

open scoped ContDiff
open Real
open EulerGevrey EulerGevreyInverse EulerGevreyFunctions

/-- Explicit smooth periodic profile with a narrow positive derivative peak. -/
def profile (δ t : ℝ) : ℝ := arctan (sin t / (1 + δ - cos t))

/-- Denominator of the derivative of the periodic profile. -/
def denominator (δ t : ℝ) : ℝ := (1 + δ) ^ 2 - 2 * (1 + δ) * cos t + 1

theorem first_denominator_pos (δ : ℝ) (hδ : 0 < δ) (t : ℝ) : 0 < 1 + δ - cos t := by
  linarith [cos_le_one t]

theorem denominator_lower (δ : ℝ) (hδ : 0 ≤ δ) (t : ℝ) : δ ^ 2 ≤ denominator δ t := by
  have h := mul_nonneg (show 0 ≤ 2 * (1 + δ) by positivity) (sub_nonneg.mpr (cos_le_one t))
  dsimp [denominator]
  nlinarith

theorem denominator_pos (δ : ℝ) (hδ : 0 < δ) (t : ℝ) : 0 < denominator δ t :=
  lt_of_lt_of_le (sq_pos_of_pos hδ) (denominator_lower δ hδ.le t)

theorem profile_contDiff (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ ∞ (profile δ) := by
  apply contDiff_arctan.comp
  exact contDiff_sin.div ((contDiff_const.add contDiff_const).sub contDiff_cos)
    (fun t => (first_denominator_pos δ hδ t).ne')

theorem profile_odd (δ t : ℝ) : profile δ (-t) = -profile δ t := by
  simp [profile, neg_div]

theorem profile_periodic (δ : ℝ) : Function.Periodic (profile δ) (2 * π) := by
  intro t
  simp [profile, sin_add_two_pi, cos_add_two_pi]

theorem profile_hasDerivAt (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (profile δ) (((1 + δ) * cos t - 1) / denominator δ t) t := by
  have hd := first_denominator_pos δ hδ t
  have he := denominator_pos δ hδ t
  have hs := sin_sq_add_cos_sq t
  have hg : HasDerivAt (fun x => sin x / (1 + δ - cos x))
      ((cos t * (1 + δ - cos t) - sin t * sin t) / (1 + δ - cos t) ^ 2) t := by
    have hfun : (sin / ((fun _ : ℝ => 1 + δ) - cos)) =
        (fun x => sin x / (1 + δ - cos x)) := rfl
    have ht := (hasDerivAt_sin t).div
      ((hasDerivAt_const t (1 + δ)).sub (hasDerivAt_cos t)) hd.ne'
    rw [hfun] at ht
    simpa only [sub_neg_eq_add, zero_add, Pi.sub_apply, Pi.div_apply] using
      ht
  have heq : (1 + (sin t / (1 + δ - cos t)) ^ 2)⁻¹ *
      ((cos t * (1 + δ - cos t) - sin t * sin t) / (1 + δ - cos t) ^ 2) =
      ((1 + δ) * cos t - 1) / denominator δ t := by
    have hds : (1 + δ - cos t) ^ 2 + sin t ^ 2 = denominator δ t := by
      dsimp [denominator]
      nlinarith
    have hnum : cos t * (1 + δ - cos t) - sin t * sin t = (1 + δ) * cos t - 1 := by
      nlinarith
    rw [hnum]
    field_simp [hd.ne', he.ne']
    rw [hds]
    ring
  exact hg.arctan.congr_deriv (by simpa only [one_div] using heq)

theorem profile_deriv (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    deriv (profile δ) t = ((1 + δ) * cos t - 1) / denominator δ t :=
  (profile_hasDerivAt δ hδ t).deriv

theorem profile_deriv_zero (δ : ℝ) (hδ : 0 < δ) : deriv (profile δ) 0 = δ⁻¹ := by
  rw [profile_deriv δ hδ]
  have he : denominator δ 0 = δ ^ 2 := by simp [denominator]; ring
  rw [he, cos_zero, mul_one]
  ring_nf
  field_simp [hδ.ne']

theorem profile_deriv_lower (δ : ℝ) (hδ : 0 < δ) (t : ℝ) : -1 ≤ deriv (profile δ) t := by
  rw [profile_deriv δ hδ, le_div_iff₀ (denominator_pos δ hδ t)]
  have h := mul_pos (show 0 < 1 + δ by linarith) (first_denominator_pos δ hδ t)
  dsimp [denominator]
  nlinarith

theorem profile_deriv_upper (δ : ℝ) (hδ : 0 < δ) (t : ℝ) : deriv (profile δ) t ≤ δ⁻¹ := by
  rw [profile_deriv δ hδ, inv_eq_one_div,
    div_le_div_iff₀ (denominator_pos δ hδ t) hδ]
  have h := mul_nonneg (mul_nonneg (show 0 ≤ 2 + δ by linarith)
    (show 0 ≤ 1 + δ by linarith)) (sub_nonneg.mpr (cos_le_one t))
  dsimp [denominator]
  nlinarith

theorem profile_mean_zero (δ : ℝ) : ∫ t in (-π)..π, profile δ t = 0 := by
  have he : (fun t => profile δ (-t)) = fun t => -profile δ t := funext (profile_odd δ)
  have hi := intervalIntegral.integral_comp_neg (f := profile δ) (a := -π) (b := π)
  rw [he, intervalIntegral.integral_neg] at hi
  simp only [neg_neg] at hi
  linarith

theorem denominator_contDiff (δ : ℝ) : ContDiff ℝ ∞ (denominator δ) := by
  exact ((contDiff_const.sub (contDiff_const.mul contDiff_cos)).add contDiff_const)

theorem denominator_derivative_bound (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (n : ℕ) (t : ℝ) : |iteratedDeriv (n + 1) (denominator δ) t| ≤ majorant 4 0 (n + 1) := by
  have he : denominator δ = fun t => ((1 + δ) ^ 2 + 1) - (2 * (1 + δ)) * cos t := by
    funext t
    dsimp [denominator]
    ring
  rw [he, iteratedDeriv_const_sub (by omega), iteratedDeriv_neg,
    iteratedDeriv_const_mul_field, abs_neg, abs_mul,
    abs_of_nonneg (show 0 ≤ 2 * (1 + δ) by positivity)]
  have hc := mul_le_mul_of_nonneg_left (abs_iteratedDeriv_cos_le_one (n + 1) t)
    (show 0 ≤ 2 * (1 + δ) by positivity)
  have hp : (4 : ℝ) ≤ 4 ^ (n + 1) := by
    have h : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith
  have hf : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) ^ 2 := by
    have hh : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_pos (n + 1)
    nlinarith
  dsimp [majorant]
  nlinarith

theorem denominator_inverse_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (fun t => (denominator δ t)⁻¹) t| ≤
      (10 * (δ ^ 2)⁻¹) * majorant (40 * (δ ^ 2)⁻¹) 0 n := by
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hA : 1 ≤ (δ ^ 2)⁻¹ := by
    apply (one_le_inv₀ hδsq).2
    nlinarith
  have hb (t : ℝ) : |(denominator δ t)⁻¹| ≤ (δ ^ 2)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (denominator_pos δ hδ t))]
    exact inv_anti₀ hδsq (denominator_lower δ hδ.le t)
  have h := reciprocal_gevrey (denominator δ) (denominator_contDiff δ)
    (fun t => (denominator_pos δ hδ t).ne') ((δ ^ 2)⁻¹) 4 (10 * (δ ^ 2)⁻¹)
    hA (by norm_num) (by ring_nf; rfl) hb (denominator_derivative_bound δ hδ.le hδ1) n t
  simpa only [show (4 : ℝ) * (10 * (δ ^ 2)⁻¹) = 40 * (δ ^ 2)⁻¹ by ring] using h

/-- The numerator of the derivative of the explicit periodic profile. -/
def numerator (δ t : ℝ) : ℝ := (1 + δ) * cos t - 1

theorem numerator_contDiff (δ : ℝ) : ContDiff ℝ ∞ (numerator δ) :=
  (contDiff_const.mul contDiff_cos).sub contDiff_const

theorem numerator_derivative_bound (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (n : ℕ) (t : ℝ) : |iteratedDeriv n (numerator δ) t| ≤ 3 := by
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero]
    dsimp [numerator]
    have ht := abs_cos_le_one t
    have h : |(1 + δ) * cos t - 1| ≤ |(1 + δ) * cos t| + |(1 : ℝ)| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + δ by positivity), abs_one] at h
    nlinarith
  | succ n =>
    have he : numerator δ = fun t => (-1 : ℝ) + (1 + δ) * cos t := by
      funext t
      dsimp [numerator]
      ring
    rw [he, iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field,
      abs_mul, abs_of_nonneg (show 0 ≤ 1 + δ by positivity)]
    have h := mul_le_mul_of_nonneg_left (abs_iteratedDeriv_cos_le_one (n + 1) t)
      (show 0 ≤ 1 + δ by positivity)
    nlinarith

theorem profile_gevrey (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (profile δ) t| ≤
      (100 * (δ ^ 2)⁻¹) * majorant (40 * (δ ^ 2)⁻¹) 0 n := by
  have hA : 1 ≤ (δ ^ 2)⁻¹ := by
    apply (one_le_inv₀ (sq_pos_of_pos hδ)).2
    nlinarith
  have hB : 1 ≤ 40 * (δ ^ 2)⁻¹ := by linarith
  have hBi : 0 ≤ 40 * (δ ^ 2)⁻¹ := by linarith
  have hAi : 0 ≤ (δ ^ 2)⁻¹ := by positivity
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, majorant, Nat.add_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    have hp := arctan_lt_pi_div_two (sin t / (1 + δ - cos t))
    have hm := neg_pi_div_two_lt_arctan (sin t / (1 + δ - cos t))
    rw [abs_le]
    dsimp [profile]
    constructor <;> nlinarith [pi_le_four]
  | succ n =>
    have hn (k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ k (numerator δ) x‖ ≤
        3 * majorant (40 * (δ ^ 2)⁻¹) 0 k := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      have hp : 1 ≤ (40 * (δ ^ 2)⁻¹) ^ k := one_le_pow₀ hB
      have hf : (1 : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
        have hh : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
        nlinarith
      have hb := numerator_derivative_bound δ hδ.le hδ1 k x
      dsimp [majorant]
      nlinarith
    have hi (k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ k (fun t => (denominator δ t)⁻¹) x‖ ≤
        (10 * (δ ^ 2)⁻¹) * majorant (40 * (δ ^ 2)⁻¹) 0 k := by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
        denominator_inverse_bound δ hδ hδ1 k x
    have hp := product_bound (numerator δ) (fun t => (denominator δ t)⁻¹)
      (numerator_contDiff δ) ((denominator_contDiff δ).inv (fun t => (denominator_pos δ hδ t).ne'))
      (40 * (δ ^ 2)⁻¹) 3 (10 * (δ ^ 2)⁻¹) hBi (by norm_num) (by positivity) hn hi n t
    have he : deriv (profile δ) = fun t => numerator δ t * (denominator δ t)⁻¹ := by
      funext t
      rw [profile_deriv δ hδ]
      rfl
    rw [iteratedDeriv_succ', he]
    have hm : majorant (40 * (δ ^ 2)⁻¹) 0 n ≤ majorant (40 * (δ ^ 2)⁻¹) 0 (n + 1) := by
      unfold majorant
      apply mul_le_mul
      · exact pow_le_pow_right₀ hB (by omega)
      · gcongr; omega
      · positivity
      · positivity
    have hp' : |iteratedDeriv n (fun t => numerator δ t * (denominator δ t)⁻¹) t| ≤
        (90 * (δ ^ 2)⁻¹) * majorant (40 * (δ ^ 2)⁻¹) 0 n := by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
        show (3 : ℝ) * 3 * (10 * (δ ^ 2)⁻¹) = 90 * (δ ^ 2)⁻¹ by ring] using hp
    exact hp'.trans (mul_le_mul (by nlinarith) hm (majorant_nonneg _ hBi _ _)
      (by positivity))

end EulerPeriodicProfile

end

section

namespace EulerAnglePartition

open EulerGevreyCutoff Set
open scoped ContDiff

/-- A compact smooth partition function whose period translates telescope. -/
def partition (T t : ℝ) : ℝ := transition (t / T) - transition (t / T - 1)

theorem partition_contDiff (T : ℝ) : ContDiff ℝ ∞ (partition T) :=
  (transition_contDiff.comp (contDiff_id.div_const T)).sub
    (transition_contDiff.comp ((contDiff_id.div_const T).sub contDiff_const))

theorem partition_nonneg (T t : ℝ) : 0 ≤ partition T t := by
  exact sub_nonneg.mpr (transition_monotone (by linarith))

theorem partition_support (T : ℝ) (hT : 0 < T) :
    tsupport (partition T) ⊆ Icc (-T) (2 * T) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  constructor
  · by_contra h
    have hq : t / T ≤ -1 := (div_le_iff₀ hT).2 (by linarith)
    exact ht (by simp [partition, transition_zero_of_le _ hq,
      transition_zero_of_le _ (show t / T - 1 ≤ -1 by linarith)])
  · by_contra h
    have hq : 2 ≤ t / T := (le_div_iff₀ hT).2 (by linarith)
    exact ht (by simp [partition, transition_one_of_ge _ (show 1 ≤ t / T by linarith),
      transition_one_of_ge _ (show 1 ≤ t / T - 1 by linarith)])

theorem partition_compactSupport (T : ℝ) (hT : 0 < T) : HasCompactSupport (partition T) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (partition_support T hT)

theorem seven_translate_identity (T t : ℝ) (hT : T ≠ 0) :
    (∑ k ∈ Finset.range 7, partition T (t + (3 - (k : ℝ)) * T)) =
      transition (t / T + 3) - transition (t / T - 4) := by
  unfold partition
  simp only [add_div, mul_div_cancel_right₀ _ hT]
  norm_num [Finset.sum_range_succ]
  ring_nf

theorem seven_translate_partition (T : ℝ) (hT : 0 < T) (t : ℝ)
    (ht : t ∈ Icc (-2 * T) (2 * T)) :
    (∑ k ∈ Finset.range 7, partition T (t + (3 - (k : ℝ)) * T)) = 1 := by
  rw [seven_translate_identity T t hT.ne']
  have hlo : -2 ≤ t / T := (le_div_iff₀ hT).2 ht.1
  have hhi : t / T ≤ 2 := (div_le_iff₀ hT).2 ht.2
  rw [transition_one_of_ge _ (show 1 ≤ t / T + 3 by linarith),
    transition_zero_of_le _ (show t / T - 4 ≤ -1 by linarith)]
  norm_num

end EulerAnglePartition

end

section

namespace EulerEnergyBootstrap

open Set Real

theorem radius_bounds (C B Δ ρ₀ S R₀ : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hΔ : 0 ≤ Δ) (hρ : 0 < ρ₀) (_hS : 0 ≤ S) (hR : 0 ≤ R₀)
    (hdecay : 2 * C * (B + Δ) * S ≤ ρ₀ / 2) (hscale : ρ₀ * R₀ ≤ 1)
    (t : ℝ) (ht : t ∈ Icc 0 S) :
    ρ₀ / 2 ≤ ρ₀ - 2 * C * (B + Δ) * t ∧
      0 < ρ₀ - 2 * C * (B + Δ) * t ∧
      (ρ₀ - 2 * C * (B + Δ) * t) * R₀ ≤ 1 := by
  have hl := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2 * C * (B + Δ) by positivity)
  have hn := mul_nonneg (show 0 ≤ 2 * C * (B + Δ) by positivity) ht.1
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

theorem shrinking_radius_cancels_loss (C B Δ ρ R₀ X : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ) (hρ : 0 < ρ)
    (hR : 0 ≤ R₀) (hscale : ρ * R₀ ≤ 1) (hX : X ≤ Δ) :
    (-2 * C * (B + Δ)) / ρ + C * (ρ⁻¹ + R₀) * (B + X) ≤ 0 := by
  have hinv : R₀ ≤ ρ⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hρ).2 (by nlinarith)
  have hp : C * (ρ⁻¹ + R₀) * (B + X) ≤ C * (ρ⁻¹ + R₀) * (B + Δ) := by
    gcongr
  have hq : C * (ρ⁻¹ + R₀) * (B + Δ) ≤ 2 * C * (B + Δ) / ρ := by
    calc
      _ ≤ C * (ρ⁻¹ + ρ⁻¹) * (B + Δ) := by gcongr
      _ = _ := by ring
  have hneg : (-2 * C * (B + Δ)) / ρ = -(2 * C * (B + Δ) / ρ) := by ring
  rw [hneg]
  linarith

/-- The shrinking-radius energy inequality closes without assuming the bootstrap conclusion. -/
theorem close_energy_estimate
    (X X' Y : ℝ → ℝ) (C B Δ r ρ₀ S R₀ : ℝ)
    (hC : 0 < C) (hB : 0 ≤ B) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hr : 0 < r) (hρ : 0 < ρ₀) (hS : 0 ≤ S) (hR : 0 ≤ R₀)
    (hdecay : 2 * C * (B + Δ) * S ≤ ρ₀ / 2) (hscale : ρ₀ * R₀ ≤ 1)
    (hsmall : 2 * r * exp (3 * C * S) ≤ Δ / 2)
    (hcont : ContinuousOn X (Icc 0 S)) (hinit : X 0 ≤ 2 * r)
    (hder : ∀ t ∈ Ico 0 S, HasDerivAt X (X' t) t)
    (hY : ∀ t ∈ Ico 0 S, 0 ≤ Y t)
    (hineq : ∀ t ∈ Ico 0 S,
      X' t ≤ C * (X t + (X t) ^ 2 + r) +
        ((-2 * C * (B + Δ)) / (ρ₀ - 2 * C * (B + Δ) * t) +
          C * ((ρ₀ - 2 * C * (B + Δ) * t)⁻¹ + R₀) * (B + X t)) * Y t) :
    ∀ t ∈ Icc 0 S, X t ≤ 2 * r * exp (3 * C * t) ∧ X t ≤ Δ / 2 := by
  let F : ℝ → ℝ := fun t => 2 * r * exp (3 * C * t)
  have hF (t : ℝ) : HasDerivAt F (3 * C * F t) t := by
    have hlin : HasDerivAt (fun s : ℝ => 3 * C * s) (3 * C) t := by
      simpa using (hasDerivAt_id t).const_mul (3 * C)
    change HasDerivAt (fun s => 2 * r * exp (3 * C * s))
      (3 * C * (2 * r * exp (3 * C * t))) t
    exact (hlin.exp.const_mul (2 * r)).congr_deriv (by ring)
  have hFle (t : ℝ) (ht : t ∈ Icc 0 S) : F t ≤ Δ / 2 := by
    calc
      F t ≤ 2 * r * exp (3 * C * S) := by dsimp [F]; gcongr; exact ht.2
      _ ≤ _ := hsmall
  have hFp (t : ℝ) : 0 < F t := by dsimp [F]; positivity
  have hFbase (t : ℝ) (ht : 0 ≤ t) : 2 * r ≤ F t := by
    have he : 1 ≤ exp (3 * C * t) := one_le_exp_iff.mpr (by positivity)
    dsimp [F]
    nlinarith
  have hbound : ∀ t ∈ Icc 0 S, X t ≤ F t := by
    apply image_le_of_deriv_right_lt_deriv_boundary hcont
      (fun t ht => (hder t ht).hasDerivWithinAt)
    · simpa only [F, mul_zero, exp_zero, mul_one] using hinit
    · exact hF
    · intro t ht hXF
      have htc : t ∈ Icc 0 S := ⟨ht.1, ht.2.le⟩
      have hrad := radius_bounds C B Δ ρ₀ S R₀ hC.le hB hΔ.le hρ hS hR hdecay hscale t htc
      have hloss := shrinking_radius_cancels_loss C B Δ _ R₀ (X t)
        hC.le hB hΔ.le hrad.2.1 hR hrad.2.2 (by rw [hXF]; linarith [hFle t htc])
      have hlossY := mul_nonpos_of_nonpos_of_nonneg hloss (hY t ht)
      have hmain := hineq t ht
      have hFt := hFp t
      have hFΔ := hFle t htc
      have hFr := hFbase t ht.1
      rw [hXF] at hmain hlossY
      have hFsq : (F t) ^ 2 ≤ F t := by nlinarith
      have hCsq := mul_le_mul_of_nonneg_left hFsq hC.le
      have hCr := mul_le_mul_of_nonneg_left hFr hC.le
      have hpos := mul_pos hC hFt
      nlinarith
  intro t ht
  exact ⟨hbound t ht, (hbound t ht).trans (hFle t ht)⟩

/-- Uniform stability from a quadratic differential inequality and small initial error. -/
theorem quadratic_stability (X X' : ℝ → ℝ) (C ε S : ℝ)
    (hC : 0 < C) (hε : 0 < ε) (hS : 0 ≤ S)
    (hsmall : 2 * ε * exp (3 * C * S) ≤ 1 / 2)
    (hcont : ContinuousOn X (Icc 0 S)) (hinit : X 0 ≤ ε)
    (hder : ∀ t ∈ Ico 0 S, HasDerivAt X (X' t) t)
    (hineq : ∀ t ∈ Ico 0 S, X' t ≤ C * (X t + (X t) ^ 2)) :
    ∀ t ∈ Icc 0 S, X t ≤ 2 * ε * exp (3 * C * S) := by
  have hρ : 0 < 4 * C * S + 1 := by positivity
  have h := close_energy_estimate X X' (fun _ => 0) C 0 1 ε (4 * C * S + 1) S 0
    hC (by norm_num) (by norm_num) (by norm_num) hε hρ hS (by norm_num)
    (by nlinarith) (by simp) hsmall hcont (by linarith) hder
    (fun _ _ => le_rfl) (fun t ht => by
      have hi := hineq t ht
      simp only [mul_zero, add_zero]
      nlinarith)
  intro t ht
  exact (h t ht).1.trans (by gcongr; exact ht.2)

end EulerEnergyBootstrap

end

section

namespace EulerEnergyParameters

open Real EulerGevreyCutoff

theorem exponential_error_small (z : ℝ) (hz : 256 ≤ z) :
    exp (-z) ≤ 1 / (8 * z ^ 3) := by
  have hz0 : 0 < z := by linarith
  have h := factorial_decay 4 z hz0.le
  norm_num only [Nat.factorial, Nat.cast_ofNat] at h
  apply (le_div_iff₀ (show 0 < 8 * z ^ 3 by positivity)).2
  have hm := mul_le_mul_of_nonneg_right (show (192 : ℝ) ≤ z by linarith)
    (show 0 ≤ z ^ 3 * exp (-z) by positivity)
  nlinarith

theorem radius_budget (z C B ρ₀ S : ℝ) (hz : 256 ≤ z)
    (_hC : 0 ≤ C) (hCz : C ≤ z) (hB : 0 ≤ B) (hBz : B ≤ 1 / (8 * z ^ 3))
    (hρ : 1 / z ^ 2 ≤ ρ₀) (hS : 0 ≤ S) (hS1 : S ≤ 1) :
    2 * C * (B + exp (-z)) * S ≤ ρ₀ / 2 := by
  have hz0 : 0 < z := by linarith
  have he := exponential_error_small z hz
  calc
    _ ≤ 2 * z * (1 / (8 * z ^ 3) + 1 / (8 * z ^ 3)) * 1 := by gcongr
    _ = (1 / z ^ 2) / 2 := by field_simp; ring
    _ ≤ ρ₀ / 2 := by linarith

theorem residual_beats_amplification (z C S L : ℝ) (hz : 256 ≤ z)
    (hC : 0 ≤ C) (hCz : C ≤ z) (_hS : 0 ≤ S) (hS1 : S ≤ 1) (hL : 1 ≤ L) :
    2 * exp (-(7 / 10) * z ^ 2 * L) * exp (3 * C * S) ≤ exp (-z) / 2 := by
  have hz0 : 0 < z := by linarith
  have hCS : C * S ≤ z := (mul_le_mul_of_nonneg_left hS1 hC).trans (by simpa using hCz)
  have hLz := mul_le_mul_of_nonneg_left hL (show 0 ≤ (7 / 10 : ℝ) * z ^ 2 by positivity)
  have hlog : -(7 / 10) * z ^ 2 * L + 3 * C * S ≤ -2 * z := by nlinarith
  have hprod : exp (-(7 / 10) * z ^ 2 * L) * exp (3 * C * S) ≤ exp (-2 * z) := by
    rw [← exp_add]
    exact exp_le_exp.mpr hlog
  have he : exp (-z) ≤ 1 / 4 := by
    have hh : 4 ≤ exp z := by linarith [add_one_le_exp z]
    simpa only [exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hh
  have heq : exp (-2 * z) = exp (-z) ^ 2 := by
    rw [show -2 * z = -z + -z by ring, exp_add, pow_two]
  rw [heq] at hprod
  nlinarith [exp_pos (-z)]

theorem frequency_transport_budget (k θ : ℝ) (hk : 1 ≤ k) (hθ : θ ≤ 1 / 4)
    (hz : 8 ≤ k ^ (θ / 2)) :
    k ^ (-(1 / 2 : ℝ)) ≤ 1 / (8 * (k ^ (θ / 2)) ^ 3) := by
  have hk0 : 0 < k := by linarith
  have hz0 : 0 < k ^ (θ / 2) := rpow_pos_of_pos hk0 _
  have hp : (k ^ (θ / 2)) ^ 4 ≤ k ^ (1 / 2 : ℝ) := by
    rw [← rpow_natCast _ 4, ← rpow_mul hk0.le]
    exact rpow_le_rpow_of_exponent_le hk (by norm_num; nlinarith)
  rw [rpow_neg hk0.le]
  calc
    _ ≤ ((k ^ (θ / 2)) ^ 4)⁻¹ := inv_anti₀ (by positivity) hp
    _ ≤ 1 / (8 * (k ^ (θ / 2)) ^ 3) := by
      rw [inv_eq_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have h := mul_le_mul_of_nonneg_right hz (pow_nonneg hz0.le 3)
      nlinarith

theorem source_coefficient_bound (P k c Q θ : ℝ) (hP : 1 ≤ P) (hk : 1 ≤ k)
    (hc : c ≤ Q) (hθ : 0 ≤ θ) (hsmall : P ^ Q ≤ k ^ (θ / 100)) :
    P ^ c ≤ k ^ (θ / 2) := by
  exact (rpow_le_rpow_of_exponent_le hP hc).trans
    (hsmall.trans (rpow_le_rpow_of_exponent_le hk (by nlinarith)))

theorem source_residual_budget (k θ C S : ℝ) (hk : 0 < k)
    (hz : 256 ≤ k ^ (θ / 2)) (hlog : 1 ≤ log k)
    (hC : 0 ≤ C) (hCk : C ≤ k ^ (θ / 2)) (hS : 0 ≤ S) (hS1 : S ≤ 1) :
    2 * exp (-(7 / 10) * k ^ θ * log k) * exp (3 * C * S) ≤
      exp (-(k ^ (θ / 2))) / 2 := by
  have he : (k ^ (θ / 2)) ^ 2 = k ^ θ := by
    rw [← rpow_natCast _ 2, ← rpow_mul hk.le]
    congr 1
    norm_num
  simpa only [he] using residual_beats_amplification (k ^ (θ / 2)) C S (log k)
    hz hC hCk hS hS1 hlog

end EulerEnergyParameters

end

section

namespace EulerWeightedConvolution

open Finset EulerPacketWeights

theorem triangular_sum_le_product (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑ n ∈ range (N + 1), ∑ l ∈ range n, a (l + 1) * b (n - l)) ≤
      (∑ l ∈ range (N + 1), a l) * (∑ j ∈ range (N + 1), b j) := by
  let e : (Σ _n : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2 + 1, p.1 - p.2)
  have hinj : Set.InjOn e ((range (N + 1)).sigma range) := by
    rintro ⟨n, l⟩ hx ⟨n', l'⟩ hy h
    have hx' := mem_sigma.mp hx
    have hy' := mem_sigma.mp hy
    have hl : l < n := mem_range.mp hx'.2
    have hl' : l' < n' := mem_range.mp hy'.2
    have heq : l + 1 = l' + 1 ∧ n - l = n' - l' := Prod.mk.inj h
    have hll : l = l' := by omega
    have hnn : n = n' := by omega
    subst l'
    subst n'
    rfl
  have himg : Finset.image e ((range (N + 1)).sigma range) ⊆
      (range (N + 1)) ×ˢ (range (N + 1)) := by
    intro p hp
    obtain ⟨⟨n, l⟩, hx, rfl⟩ := mem_image.mp hp
    have hx' := mem_sigma.mp hx
    have hn := mem_range.mp hx'.1
    have hl := mem_range.mp hx'.2
    change n < N + 1 at hn
    change l < n at hl
    simp only [e, mem_product, mem_range]
    omega
  calc
    _ = ∑ p ∈ (range (N + 1)).sigma range, a (p.2 + 1) * b (p.1 - p.2) :=
      sum_sigma' _ _ _
    _ ≤ ∑ p ∈ (range (N + 1)) ×ˢ (range (N + 1)), a p.1 * b p.2 :=
      sum_le_sum_of_injOn e hinj himg (fun _ _ => le_rfl)
        (fun p _ _ => mul_nonneg (ha p.1) (hb p.2))
    _ = _ := by rw [sum_product, ← sum_mul_sum]

theorem external_commutator_term (ρ : ℝ) (hρ : 0 < ρ) (j l : ℕ) (hl : 1 ≤ l)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    weight ρ (j + l) * ((j + l).choose l : ℝ) * a * b ≤
      ρ⁻¹ * (weight ρ l * a) * (((j + 1 : ℕ) : ℝ) * weight ρ (j + 1) * b) := by
  have hden : 0 < weight ρ l * ((j + 1 : ℕ) : ℝ) * weight ρ (j + 1) := by
    have h1 := weight_pos hρ l
    have h2 := weight_pos hρ (j + 1)
    positivity
  have h := (div_le_iff₀ hden).mp (external_commutator_ratio_le ρ hρ j l hl)
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ha) hb
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hp

/-- The full truncated external-commutator convolution has a constant independent of the cutoff. -/
theorem external_commutator_sum (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑ n ∈ range (N + 1), ∑ l ∈ range n,
      weight ρ n * (n.choose (l + 1) : ℝ) * a (l + 1) * b (n - l)) ≤
      ρ⁻¹ * (∑ l ∈ range (N + 1), weight ρ l * a l) *
        (∑ j ∈ range (N + 1), (j : ℝ) * weight ρ j * b j) := by
  have hp : ∀ n, 0 ≤ weight ρ n := fun n => (weight_pos hρ n).le
  calc
    _ ≤ ∑ n ∈ range (N + 1), ∑ l ∈ range n,
        ρ⁻¹ * (weight ρ (l + 1) * a (l + 1)) *
          (((n - l : ℕ) : ℝ) * weight ρ (n - l) * b (n - l)) := by
      apply sum_le_sum
      intro n _
      apply sum_le_sum
      intro l hl
      have hln := mem_range.mp hl
      have h := external_commutator_term ρ hρ (n - (l + 1)) (l + 1) (by omega)
        (a (l + 1)) (b (n - l)) (ha _) (hb _)
      have h1 : n - (l + 1) + (l + 1) = n := by omega
      have h2 : n - (l + 1) + 1 = n - l := by omega
      simpa only [h1, h2] using h
    _ = ρ⁻¹ * (∑ n ∈ range (N + 1), ∑ l ∈ range n,
        (weight ρ (l + 1) * a (l + 1)) *
          (((n - l : ℕ) : ℝ) * weight ρ (n - l) * b (n - l))) := by
      simp only [mul_assoc, mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hρ.le)
      exact triangular_sum_le_product N (fun l => weight ρ l * a l)
        (fun j => (j : ℝ) * weight ρ j * b j)
        (fun l => mul_nonneg (hp l) (ha l))
        (fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (hp j)) (hb j))

theorem shifted_triangular_sum_le_product (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑ n ∈ range N, ∑ l ∈ range (n + 1), a l * b (n - l + 1)) ≤
      2 * (∑ l ∈ range (N + 1), a l) * (∑ j ∈ range (N + 1), b j) := by
  have hi (n : ℕ) : (∑ l ∈ range (n + 1), a l * b (n - l + 1)) =
      (∑ l ∈ range n, a (l + 1) * b (n - l)) + a 0 * b (n + 1) := by
    rw [sum_range_succ']
    congr 1
    apply sum_congr rfl
    intro l hl
    have : n - (l + 1) + 1 = n - l := by have := mem_range.mp hl; omega
    rw [this]
  simp_rw [hi]
  rw [sum_add_distrib]
  have hrest : (∑ n ∈ range N, ∑ l ∈ range n, a (l + 1) * b (n - l)) ≤
      (∑ l ∈ range (N + 1), a l) * (∑ j ∈ range (N + 1), b j) := by
    apply le_trans _ (triangular_sum_le_product N a b ha hb)
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro n _ _
    exact sum_nonneg (fun l _ => mul_nonneg (ha _) (hb _))
  have ha0 : a 0 ≤ ∑ l ∈ range (N + 1), a l :=
    single_le_sum (fun l _ => ha l) (mem_range.mpr (by omega))
  have hsum : (∑ n ∈ range N, b (n + 1)) ≤ ∑ j ∈ range (N + 1), b j := by
    rw [sum_range_succ']
    linarith [hb 0]
  have hfirst : (∑ n ∈ range N, a 0 * b (n + 1)) ≤
      (∑ l ∈ range (N + 1), a l) * (∑ j ∈ range (N + 1), b j) := by
    rw [← mul_sum]
    exact mul_le_mul ha0 hsum (sum_nonneg (fun n _ => hb _))
      (sum_nonneg (fun n _ => ha _))
  nlinarith

theorem shifted_source_term (ρ : ℝ) (hρ : 0 < ρ) (j l : ℕ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((j + l + 1 : ℕ) : ℝ) * weight ρ (j + l + 1) * ((j + l).choose l : ℝ) * a * b ≤
      (weight ρ l * a) * (((j + 1 : ℕ) : ℝ) * weight ρ (j + 1) * b) := by
  have hden : 0 < weight ρ l * ((j + 1 : ℕ) : ℝ) * weight ρ (j + 1) := by
    have h1 := weight_pos hρ l
    have h2 := weight_pos hρ (j + 1)
    positivity
  have h := (div_le_iff₀ hden).mp (shifted_source_ratio_le_one ρ hρ.ne' j l)
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ha) hb
  simpa only [one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using hp

/-- The pressure-source derivative shift sums with a cutoff-independent constant. -/
theorem shifted_source_sum (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑ n ∈ range N, ∑ l ∈ range (n + 1),
      ((n + 1 : ℕ) : ℝ) * weight ρ (n + 1) * (n.choose l : ℝ) * a l * b (n - l + 1)) ≤
      2 * (∑ l ∈ range (N + 1), weight ρ l * a l) *
        (∑ j ∈ range (N + 1), (j : ℝ) * weight ρ j * b j) := by
  have hp : ∀ n, 0 ≤ weight ρ n := fun n => (weight_pos hρ n).le
  calc
    _ ≤ ∑ n ∈ range N, ∑ l ∈ range (n + 1),
        (weight ρ l * a l) * (((n - l + 1 : ℕ) : ℝ) * weight ρ (n - l + 1) * b (n - l + 1)) := by
      apply sum_le_sum
      intro n _
      apply sum_le_sum
      intro l hl
      have hln := mem_range.mp hl
      have h := shifted_source_term ρ hρ (n - l) l (a l) (b (n - l + 1)) (ha _) (hb _)
      have he : n - l + l = n := by omega
      simpa only [he] using h
    _ ≤ _ := shifted_triangular_sum_le_product N (fun l => weight ρ l * a l)
      (fun j => (j : ℝ) * weight ρ j * b j)
      (fun l => mul_nonneg (hp l) (ha l))
      (fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (hp j)) (hb j))

end EulerWeightedConvolution

end

section

namespace EulerWeightedEnergy

open Finset EulerPacketWeights

theorem weight_hasDerivAt (ρ : ℝ → ℝ) (ρ' t : ℝ) (hρ : HasDerivAt ρ ρ' t)
    (hpos : 0 < ρ t) (n : ℕ) :
    HasDerivAt (fun s => weight (ρ s) n)
      ((ρ' / ρ t) * (n : ℝ) * weight (ρ t) n) t := by
  have he : ((n : ℝ) * (ρ t) ^ (n - 1) * ρ') / (n.factorial : ℝ) ^ 2 =
      (ρ' / ρ t) * (n : ℝ) * weight (ρ t) n := by
    cases n with
    | zero => simp
    | succ n =>
      simp only [weight, Nat.succ_sub_one, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp [hpos.ne', factorial_cast_ne_zero]
  exact ((hρ.pow n).div_const ((n.factorial : ℝ) ^ 2)).congr_deriv he

/-- Exact differentiation of the finite weighted Gevrey energy, including radius loss. -/
theorem finite_weighted_energy_hasDerivAt
    (ρ : ℝ → ℝ) (ρ' t : ℝ) (hρ : HasDerivAt ρ ρ' t) (hpos : 0 < ρ t)
    (E : ℕ → ℝ → ℝ) (E' : ℕ → ℝ) (N : ℕ)
    (hE : ∀ n ∈ range (N + 1), HasDerivAt (E n) (E' n) t) :
    HasDerivAt (fun s => ∑ n ∈ range (N + 1), weight (ρ s) n * E n s)
      ((∑ n ∈ range (N + 1), weight (ρ t) n * E' n) +
        (ρ' / ρ t) * ∑ n ∈ range (N + 1), (n : ℝ) * weight (ρ t) n * E n t) t := by
  have h : HasDerivAt (fun s => ∑ n ∈ range (N + 1), weight (ρ s) n * E n s)
      (∑ n ∈ range (N + 1), ((ρ' / ρ t) * (n : ℝ) * weight (ρ t) n * E n t +
        weight (ρ t) n * E' n)) t := by
    exact HasDerivAt.fun_sum (u := range (N + 1))
      (fun n hn => (weight_hasDerivAt ρ ρ' t hρ hpos n).fun_mul (hE n hn))
  apply h.congr_deriv
  rw [sum_add_distrib]
  simp only [mul_assoc, mul_sum]
  ring

end EulerWeightedEnergy

end

section

namespace EulerGraphPullback

open InnerProductSpace Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The linear graph carrying the oscillating phase. -/
def graphMap (k : ℝ) (m : E) : E →L[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.id ℝ E).prod (k • toDual ℝ E m)

/-- The constant lifted differential direction associated with a spatial vector. -/
def liftedDirection (κ : ℝ) (m : E) : E →L[ℝ] (E × ℝ) :=
  (κ • ContinuousLinearMap.id ℝ E).prod (toDual ℝ E m)

theorem graphMap_apply (k : ℝ) (m v : E) : graphMap k m v = (v, k * ⟪m, v⟫_ℝ) := rfl

theorem liftedDirection_apply (κ : ℝ) (m v : E) :
    liftedDirection κ m v = (κ • v, ⟪m, v⟫_ℝ) := rfl

theorem graph_direction_identity (k κ : ℝ) (hκ : k * κ = 1) (m v : E) :
    graphMap k m v = k • liftedDirection κ m v := by
  rw [graphMap_apply, liftedDirection_apply]
  ext <;> simp [smul_smul, hκ]

theorem graph_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E × ℝ → F) (k κ : ℝ) (hκ : k * κ = 1) (m x v : E)
    (hf : DifferentiableAt ℝ f (graphMap k m x)) :
    fderiv ℝ (fun y => f (graphMap k m y)) x v =
      k • fderiv ℝ f (graphMap k m x) (liftedDirection κ m v) := by
  have h : HasFDerivAt (fun y => f (graphMap k m y))
      ((fderiv ℝ f (graphMap k m x)).comp (graphMap k m)) x :=
    hf.hasFDerivAt.comp x (graphMap k m).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, graph_direction_identity k κ hκ m v, map_smul]

/-- A smooth vector field with symmetric derivative has a genuine smooth scalar potential. -/
theorem smooth_gradient_potential (v : E → E) (hv : ContDiff ℝ ∞ v)
    (hsymm : ∀ x a b, ⟪fderiv ℝ v x a, b⟫_ℝ = ⟪fderiv ℝ v x b, a⟫_ℝ) :
    ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ ∀ x, gradient p x = v x := by
  let form : E → E →L[ℝ] ℝ := fun x => toDual ℝ E (v x)
  have hω : ContDiff ℝ ∞ form := (toDual ℝ E).toContinuousLinearEquiv.contDiff.comp hv
  have hωd (x : E) : HasFDerivAt form
      ((toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ v x)) x :=
    (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      ((hv.differentiable (by simp)) x).hasFDerivAt
  obtain ⟨p, hp⟩ := (convex_univ : Convex ℝ (univ : Set E)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (hω.differentiable (by simp)).differentiableOn (fun x _ a b => by
      rw [(hωd x).fderiv]
      change ⟪fderiv ℝ v x a, b⟫_ℝ = ⟪fderiv ℝ v x b, a⟫_ℝ
      exact hsymm x a b)
  have hp' (x : E) : HasFDerivAt p (form x) x := hp x (mem_univ _)
  have hpd : Differentiable ℝ p := fun x => (hp' x).differentiableAt
  have hpf : fderiv ℝ p = form := funext (fun x => (hp' x).fderiv)
  refine ⟨p, ?_, ?_⟩
  · rw [contDiff_infty_iff_fderiv]
    exact ⟨hpd, by rwa [hpf]⟩
  · intro x
    rw [gradient, (hp' x).fderiv]
    exact (toDual ℝ E).symm_apply_apply (v x)

/-- Closedness for the lifted derivatives becomes a scalar pressure potential on the graph. -/
theorem lifted_closed_field_has_graph_potential (p : E × ℝ → E)
    (hp : ContDiff ℝ ∞ p) (k κ : ℝ) (hκ : k * κ = 1) (m : E)
    (hclosed : ∀ z a b,
      ⟪fderiv ℝ p z (liftedDirection κ m a), b⟫_ℝ =
        ⟪fderiv ℝ p z (liftedDirection κ m b), a⟫_ℝ) :
    ∃ q : E → ℝ, ContDiff ℝ ∞ q ∧
      ∀ x, gradient q x = κ • p (graphMap k m x) := by
  let v : E → E := fun x => κ • p (graphMap k m x)
  have hv : ContDiff ℝ ∞ v := (hp.comp (graphMap k m).contDiff).const_smul κ
  apply smooth_gradient_potential v hv
  intro x a b
  have hg := (hp.differentiable (by simp)) (graphMap k m x)
  have hd : fderiv ℝ v x = κ • fderiv ℝ (fun y => p (graphMap k m y)) x := by
    exact ((hg.comp x (graphMap k m).differentiableAt).hasFDerivAt.const_smul κ).fderiv
  rw [hd]
  simp only [smul_apply, real_inner_smul_left, graph_fderiv p k κ hκ m x a hg,
    graph_fderiv p k κ hκ m x b hg]
  rw [hclosed]

end EulerGraphPullback

end

section

namespace EulerBreakdownCriterion

open Filter Set EulerSmoothLimit
open scoped Topology

theorem no_escape_near_compact_trajectory
    {E : Type*} [NormedAddCommGroup E]
    (reference : ℝ → E) (samples : ℕ → E) (times errors : ℕ → ℝ) (S : ℝ)
    (hc : ContinuousOn reference (Icc 0 S))
    (ht : ∀ n, times n ∈ Icc 0 S)
    (he : Tendsto errors atTop (nhds 0))
    (hd : ∀ᶠ n in atTop, ‖samples n - reference (times n)‖ ≤ errors n) :
    ¬ Tendsto (fun n => ‖samples n‖) atTop atTop := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  intro hg
  have hε : ∀ᶠ n in atTop, errors n < 1 := he.eventually (gt_mem_nhds (by norm_num))
  have hlarge : ∀ᶠ n in atTop, C + 2 ≤ ‖samples n‖ :=
    hg.eventually (eventually_ge_atTop (C + 2))
  obtain ⟨n, hnε, hnlarge, hnd⟩ := (hε.and (hlarge.and hd)).exists
  have hnorm : ‖samples n‖ ≤ ‖samples n - reference (times n)‖ + ‖reference (times n)‖ := by
    calc
      _ = ‖(samples n - reference (times n)) + reference (times n)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have href := hC (times n) (ht n)
  have herr := hnd
  linarith

/-- The final gradient contradiction, expressed with actual Fréchet derivatives at the origin. -/
theorem no_gradient_escape_under_C1_comparison
    (u : ℝ → Space → Space) (U : ℕ → ℝ → Space → Space)
    (times errors : ℕ → ℝ) (S : ℝ)
    (hc : ContinuousOn (fun t => fderiv ℝ (u t) 0) (Icc 0 S))
    (ht : ∀ n, times n ∈ Icc 0 S)
    (he : Tendsto errors atTop (nhds 0))
    (hd : ∀ n, ‖fderiv ℝ (U n (times n)) 0 - fderiv ℝ (u (times n)) 0‖ ≤ errors n) :
    ¬ Tendsto (fun n => ‖fderiv ℝ (U n (times n)) 0‖) atTop atTop :=
  no_escape_near_compact_trajectory (fun t => fderiv ℝ (u t) 0)
    (fun n => fderiv ℝ (U n (times n)) 0) times errors S hc ht he (Eventually.of_forall hd)

end EulerBreakdownCriterion

end

section

namespace EulerSobolevBreakdown

open EulerSmoothLimit EulerSobolev EulerSmoothSobolev EulerEnergyBootstrap
open Filter Set MeasureTheory
open scoped ContDiff Topology

/-- The final comparison argument, with an actual physical H³ norm. A quadratic
energy estimate and vanishing initial error rule out divergent origin gradients
against a smooth reference solution on a compact time interval. -/
theorem no_gradient_escape_from_sobolev_energy
    (u : ℝ → Space → Space) (U : ℕ → ℝ → Space → Space)
    (X X' : ℕ → ℝ → ℝ) (ε times : ℕ → ℝ) (C S : ℝ)
    (hC : 0 < C) (hS : 0 ≤ S) (hε : ∀ n, 0 < ε n)
    (hεlim : Tendsto ε atTop (nhds 0))
    (hu : ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (u t))
    (hU : ∀ n t, t ∈ Icc 0 S → ContDiff ℝ ∞ (U n t))
    (hL2 : ∀ n t, t ∈ Icc 0 S → ∀ j ≤ 3,
      MemLp (iteratedFDeriv ℝ j (fun x => U n t x - u t x)) 2 volume)
    (hmajor : ∀ n t, t ∈ Icc 0 S →
      realTensorSobolevNorm 3 3 (fun x => U n t x - u t x) ≤ X n t)
    (hcont : ∀ n, ContinuousOn (X n) (Icc 0 S))
    (hinit : ∀ n, X n 0 ≤ ε n)
    (hder : ∀ n t, t ∈ Ico 0 S → HasDerivAt (X n) (X' n t) t)
    (hineq : ∀ n t, t ∈ Ico 0 S → X' n t ≤ C * (X n t + (X n t) ^ 2))
    (href : ContinuousOn (fun t => fderiv ℝ (u t) 0) (Icc 0 S))
    (ht : ∀ n, times n ∈ Icc 0 S) :
    ¬ Tendsto (fun n => ‖fderiv ℝ (U n (times n)) 0‖) atTop atTop := by
  let A : ℝ := 9 * smoothEmbeddingConstant
  let errors : ℕ → ℝ := fun n => A * (2 * ε n * Real.exp (3 * C * S))
  have hA : 0 ≤ A := mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg
  have hlim : Tendsto (fun n => 2 * ε n * Real.exp (3 * C * S)) atTop (nhds 0) := by
    simpa using (hεlim.const_mul 2).mul_const (Real.exp (3 * C * S))
  have helim : Tendsto errors atTop (nhds 0) := by
    simpa [errors] using hlim.const_mul A
  have hsmall : ∀ᶠ n in atTop, 2 * ε n * Real.exp (3 * C * S) ≤ 1 / 2 :=
    hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  apply EulerBreakdownCriterion.no_escape_near_compact_trajectory
    (fun t => fderiv ℝ (u t) 0) (fun n => fderiv ℝ (U n (times n)) 0)
    times errors S href ht helim
  filter_upwards [hsmall] with n hn
  have hX := quadratic_stability (X n) (X' n) C (ε n) S hC (hε n) hS hn
    (hcont n) (hinit n) (hder n) (hineq n) (times n) (ht n)
  have hs : ContDiff ℝ ∞ (fun x => U n (times n) x - u (times n) x) :=
    (hU n (times n) (ht n)).sub (hu (times n) (ht n))
  have hsob := real_smooth_fderiv_le_H3 3 _ hs (hL2 n (times n) (ht n)) 0
  have hdiff : fderiv ℝ (fun x => U n (times n) x - u (times n) x) 0 =
      fderiv ℝ (U n (times n)) 0 - fderiv ℝ (u (times n)) 0 :=
    (((hU n (times n) (ht n)).differentiable (by simp) 0).hasFDerivAt.sub
      ((hu (times n) (ht n)).differentiable (by simp) 0).hasFDerivAt).fderiv
  rw [hdiff] at hsob
  exact hsob.trans (mul_le_mul_of_nonneg_left
    ((hmajor n (times n) (ht n)).trans hX) hA)

end EulerSobolevBreakdown

end

section

namespace EulerDeformationVolume

open Matrix Set MeasureTheory

/-- Jacobi's formula along the three-dimensional deformation equation, including
singular matrices; no inverse determinant is used. -/
theorem determinant_hasDerivAt (F M : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) ((M t * F t) i j) t) :
    HasDerivAt (fun s => (F s).det) ((M t).trace * (F t).det) t := by
  have h := (((((hF 0 0).mul (hF 1 1)).mul (hF 2 2)).sub
    (((hF 0 0).mul (hF 1 2)).mul (hF 2 1))).sub
    (((hF 0 1).mul (hF 1 0)).mul (hF 2 2))).add
    (((hF 0 1).mul (hF 1 2)).mul (hF 2 0))
  have h' := (h.add (((hF 0 2).mul (hF 1 0)).mul (hF 2 1))).sub
    (((hF 0 2).mul (hF 1 1)).mul (hF 2 0))
  have hd := h'.congr_deriv (g' := (M t).trace * (F t).det) (by
    simp only [Pi.mul_apply, mul_apply, Fin.sum_univ_three, trace, diag, det_fin_three]
    ring)
  convert hd using 1 <;> first | rfl | (funext s; exact det_fin_three (F s))

/-- A trace-free velocity gradient preserves the actual deformation determinant. -/
theorem determinant_eq_one (F M : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (a b : ℝ)
    (hF : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivAt (fun s => F s i j) ((M t * F t) i j) t)
    (htrace : ∀ t ∈ Ico a b, (M t).trace = 0) (hinit : (F a).det = 1) :
    ∀ t ∈ Icc a b, (F t).det = 1 := by
  have hc : ContinuousOn (fun t => (F t).det) (Icc a b) :=
    fun t ht => (determinant_hasDerivAt F M t (hF t ht)).continuousAt.continuousWithinAt
  have hz : ∀ t ∈ Ico a b, HasDerivWithinAt (fun s => (F s).det) 0 (Ici t) t := by
    intro t ht
    have hd := determinant_hasDerivAt F M t (hF t ⟨ht.1, ht.2.le⟩)
    rw [htrace t ht, zero_mul] at hd
    exact hd.hasDerivWithinAt
  intro t ht
  exact (constant_of_has_deriv_right_zero hc hz t ht).trans hinit

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A bijective differentiable map with unit Jacobian preserves Lebesgue measure. -/
theorem measurePreserving_of_det_one (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E → E) (F : E → E →L[ℝ] E)
    (hf : ∀ x, HasFDerivAt f (F x) x) (hbij : Function.Bijective f)
    (hdet : ∀ x, (F x).det = 1) : MeasurePreserving f μ μ := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  refine ⟨hc.measurable, ?_⟩
  have hm := map_withDensity_abs_det_fderiv_eq_addHaar μ
    (s := (univ : Set E)) (f' := F) MeasurableSet.univ.nullMeasurableSet
    (fun x _ => (hf x).hasFDerivWithinAt) hbij.1.injOn
  simp only [hdet, abs_one, ENNReal.ofReal_one, Measure.restrict_univ,
    image_univ, hbij.2.range_eq] at hm
  change Measure.map f (μ.withDensity 1) = μ at hm
  rwa [withDensity_one] at hm

end ChangeOfVariables

end EulerDeformationVolume

end

section

namespace EulerCylinderGraphTrace

open MeasureTheory EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
open Set
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [Fact (0 < period)] [CompleteSpace F] in
theorem angular_hasDerivAt (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : Vector3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x, (s : AddCircle period)))
      (fieldDerivative period (0, 1) f (x, (t : AddCircle period))) t := by
  have hd := ((hf 0).differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have he := fderiv_localFieldLift_cover period f (x, t)
  change fderiv ℝ (localFieldLift period f (x, (t : AddCircle period))) 0 =
    fderiv ℝ (localFieldLift period f 0) (x, t) at he
  change HasDerivAt _ ((fderiv ℝ (localFieldLift period f (x, (t : AddCircle period))) 0) (0, 1)) t
  rw [he]
  simpa [Function.comp_def, localFieldLift] using hd

/-- Point evaluation in the periodic coordinate costs one angular derivative,
with a bound independent of the chosen phase. -/
theorem cylinder_pointwise_trace (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (x : Vector3) (θ : AddCircle period) :
    ‖f (x, θ)‖ ^ 2 ≤
      (2 / period) * (∫ s : AddCircle period, ‖f (x, s)‖ ^ 2) +
      (2 * period) * (∫ s : AddCircle period,
        ‖fieldDerivative period (0, 1) f (x, s)‖ ^ 2) := by
  have hT : 0 < period := Fact.out
  let θ₀ := AddCircle.equivIco period 0 θ
  have hθ : (θ₀ : ℝ) ∈ Icc 0 period := by
    have hh := θ₀.property
    simp only [zero_add] at hh
    exact ⟨hh.1, hh.2.le⟩
  have hcont : Continuous (fun s : ℝ => fieldDerivative period (0, 1) f
      (x, (s : AddCircle period))) := by
    exact (smoothField_continuous period _
      (fieldDerivative_smooth period (0, 1) f hf)).comp
      (continuous_const.prodMk (AddCircle.continuous_mk' period))
  have h := EulerIntervalTrace.pointwise_H1_trace
    (fun s : ℝ => f (x, (s : AddCircle period)))
    (fun s : ℝ => fieldDerivative period (0, 1) f (x, (s : AddCircle period)))
    0 period hT hcont.continuousOn (fun s _ => angular_hasDerivAt period f hf x s)
    θ₀ hθ
  have hcoe : ((θ₀ : ℝ) : AddCircle period) = θ := AddCircle.coe_equivIco
  rw [hcoe] at h
  have hfi := AddCircle.intervalIntegral_preimage period 0
    (fun s : AddCircle period => ‖f (x, s)‖ ^ 2)
  have hdi := AddCircle.intervalIntegral_preimage period 0
    (fun s : AddCircle period => ‖fieldDerivative period (0, 1) f (x, s)‖ ^ 2)
  simp only [zero_add] at hfi hdi
  simpa only [sub_zero, hfi, hdi] using h

/-- Pullback to any continuous phase graph preserves square integrability.
The estimate has no dependence on the phase frequency. -/
theorem graph_memLp_and_energy_bound (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : MemLp f 2 (liftMeasure period))
    (hdL2 : MemLp (fieldDerivative period (0, 1) f) 2 (liftMeasure period))
    (θ : Vector3 → AddCircle period) (hθ : Continuous θ) :
    MemLp (fun x => f (x, θ x)) 2 volume ∧
      (∫ x : Vector3, ‖f (x, θ x)‖ ^ 2) ≤
        (2 / period) * (∫ z, ‖f z‖ ^ 2 ∂liftMeasure period) +
        (2 * period) * (∫ z, ‖fieldDerivative period (0, 1) f z‖ ^ 2
          ∂liftMeasure period) := by
  have hfc : Continuous (fun x => f (x, θ x)) :=
    (smoothField_continuous period f hf).comp (continuous_id.prodMk hθ)
  have hfint := hfL2.norm.integrable_sq
  have hdint := hdL2.norm.integrable_sq
  have hi := (hfint.integral_prod_left.const_mul (2 / period)).add
    (hdint.integral_prod_left.const_mul (2 * period))
  have hgraph : Integrable (fun x => ‖f (x, θ x)‖ ^ 2) volume := by
    apply hi.mono' (hfc.norm.pow 2).aestronglyMeasurable
    filter_upwards [] with x
    change ‖‖f (x, θ x)‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f (x, θ x)‖)]
    exact cylinder_pointwise_trace period f hf x (θ x)
  refine ⟨(memLp_two_iff_integrable_sq_norm hfc.aestronglyMeasurable).mpr hgraph, ?_⟩
  have hbound := integral_mono hgraph hi (fun x => cylinder_pointwise_trace period f hf x (θ x))
  simp only [Pi.add_apply] at hbound
  rw [integral_add (hfint.integral_prod_left.const_mul (2 / period))
    (hdint.integral_prod_left.const_mul (2 * period)), integral_const_mul, integral_const_mul,
    integral_integral hfint, integral_integral hdint] at hbound
  exact hbound

end EulerCylinderGraphTrace

end

section

namespace EulerLiftedEulerAlgebra

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Forget the angle while retaining time and the particle label. -/
def parameterProjection : (ℝ × (E × ℝ)) →L[ℝ] (ℝ × E) :=
  (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ)))

/-- The velocity in particle coordinates associated with the lifted unknown. -/
def liftedVelocity (κ : ℝ) (F : ℝ × E → E →L[ℝ] E)
    (z : ℝ × (E × ℝ) → E) (q : ℝ × (E × ℝ)) : E :=
  κ • F (q.1, q.2.1) (z q)

omit [CompleteSpace E] in
theorem liftedVelocity_fderiv (κ : ℝ) (F : ℝ × E → E →L[ℝ] E)
    (z : ℝ × (E × ℝ) → E) (q : ℝ × (E × ℝ))
    (DF : (ℝ × E) →L[ℝ] (E →L[ℝ] E)) (Dz : (ℝ × (E × ℝ)) →L[ℝ] E)
    (hF : HasFDerivAt F DF (q.1, q.2.1)) (hz : HasFDerivAt z Dz q)
    (v : ℝ × (E × ℝ)) :
    fderiv ℝ (liftedVelocity κ F z) q v =
      κ • (DF (v.1, v.2.1) (z q) + F (q.1, q.2.1) (Dz v)) := by
  have hp : HasFDerivAt (fun r : ℝ × (E × ℝ) => F (r.1, r.2.1))
      (DF.comp parameterProjection) q := hF.comp q (parameterProjection (E := E)).hasFDerivAt
  have hd : HasFDerivAt (fun r => κ • F (r.1, r.2.1) (z r))
      (κ • ((F (q.1, q.2.1)).comp Dz + (DF.comp parameterProjection).flip (z q))) q :=
    (hp.clm_apply hz).const_smul κ
  rw [show liftedVelocity κ F z = (fun r => κ • F (r.1, r.2.1) (z r)) from rfl,
    hd.fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, parameterProjection, ContinuousLinearMap.prod_apply]
  congr 1
  exact add_comm _ _

/-- Exact transformation of the normalized Euler residual into the lifted
equation (16), using the actual derivatives of F and z. -/
theorem lifted_euler_residual (κ : ℝ) (F : ℝ × E → E →L[ℝ] E)
    (z : ℝ × (E × ℝ) → E) (q : ℝ × (E × ℝ))
    (DF : (ℝ × E) →L[ℝ] (E →L[ℝ] E)) (Dz : (ℝ × (E × ℝ)) →L[ℝ] E)
    (hF : HasFDerivAt F DF (q.1, q.2.1)) (hz : HasFDerivAt z Dz q)
    (A : E ≃L[ℝ] E) (hA : F (q.1, q.2.1) = A.toContinuousLinearMap)
    (m p : E) :
    fderiv ℝ (liftedVelocity κ F z) q (1, (0, 0)) +
      DF (1, 0) (A.symm (liftedVelocity κ F z q)) +
      fderiv ℝ (liftedVelocity κ F z) q (0, (κ • z q, ⟪m, z q⟫_ℝ)) +
      κ • A.symm.toContinuousLinearMap.adjoint p =
    κ • A (Dz (1, (0, 0)) + (2 : ℝ) • A.symm (DF (1, 0) (z q)) +
      Dz (0, (κ • z q, ⟪m, z q⟫_ℝ)) +
      κ • A.symm (DF (0, z q) (z q)) +
      A.symm (A.symm.toContinuousLinearMap.adjoint p)) := by
  rw [liftedVelocity_fderiv κ F z q DF Dz hF hz,
    liftedVelocity_fderiv κ F z q DF Dz hF hz]
  have harg : ((0 : ℝ), κ • z q) = κ • ((0 : ℝ), z q) := by simp
  simp only [liftedVelocity, hA, ContinuousLinearEquiv.coe_coe, map_smul,
    ContinuousLinearEquiv.symm_apply_apply, harg, smul_apply, map_add,
    ContinuousLinearEquiv.apply_symm_apply]
  module

end EulerLiftedEulerAlgebra

end

section

namespace EulerWeightedPressure

open Finset EulerPacketWeights EulerWeightedConvolution EulerGevrey

theorem lower_triangle_sum_le_product (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    (∑ n ∈ range (N + 1), ∑ l ∈ range n, a (l + 1) * b (n - (l + 1))) ≤
      (∑ l ∈ range (N + 1), a l) * (∑ j ∈ range (N + 1), b j) := by
  let e : (Σ _n : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2 + 1, p.1 - (p.2 + 1))
  have hinj : Set.InjOn e ((range (N + 1)).sigma range) := by
    rintro ⟨n, l⟩ hx ⟨n', l'⟩ hy h
    have hx' := mem_sigma.mp hx
    have hy' := mem_sigma.mp hy
    have hl : l < n := mem_range.mp hx'.2
    have hl' : l' < n' := mem_range.mp hy'.2
    have heq : l + 1 = l' + 1 ∧ n - (l + 1) = n' - (l' + 1) := Prod.mk.inj h
    have hll : l = l' := by omega
    have hnn : n = n' := by omega
    subst l'
    subst n'
    rfl
  have himg : Finset.image e ((range (N + 1)).sigma range) ⊆
      (range (N + 1)) ×ˢ (range (N + 1)) := by
    intro p hp
    obtain ⟨⟨n, l⟩, hx, rfl⟩ := mem_image.mp hp
    have hx' := mem_sigma.mp hx
    have hn := mem_range.mp hx'.1
    have hl := mem_range.mp hx'.2
    change n < N + 1 at hn
    change l < n at hl
    simp only [e, mem_product, Finset.mem_range]
    omega
  calc
    _ = ∑ p ∈ (range (N + 1)).sigma range, a (p.2 + 1) * b (p.1 - (p.2 + 1)) :=
      sum_sigma' _ _ _
    _ ≤ ∑ p ∈ (range (N + 1)) ×ˢ (range (N + 1)), a p.1 * b p.2 :=
      sum_le_sum_of_injOn e hinj himg (fun _ _ => le_rfl)
        (fun p _ _ => mul_nonneg (ha p.1) (hb p.2))
    _ = _ := by rw [sum_product, ← sum_mul_sum]

theorem geometric_lower_triangle (q : ℝ) (hq : 0 ≤ q) (hhalf : q ≤ 1 / 2)
    (N : ℕ) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) :
    (∑ n ∈ range (N + 1), ∑ l ∈ range n, q ^ (l + 1) * b (n - (l + 1))) ≤
      (2 * q) * ∑ j ∈ range (N + 1), b j := by
  let a : ℕ → ℝ := fun n => if n = 0 then 0 else q ^ n
  have ha : ∀ n, 0 ≤ a n := fun n => by dsimp [a]; split <;> positivity
  have h := lower_triangle_sum_le_product N a b ha hb
  have hsum : (∑ l ∈ range (N + 1), a l) ≤ 2 * q := by
    rw [sum_range_succ']
    simpa [a] using geometric_tail_le_two_mul q hq hhalf N
  simp only [a, Nat.add_one_ne_zero, ↓reduceIte] at h
  exact h.trans (mul_le_mul_of_nonneg_right hsum (sum_nonneg (fun j _ => hb j)))

theorem shifted_weight_kernel (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (j l : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
    ((j + l + 1 : ℕ) : ℝ) * weight ρ (j + l + 1) * ((j + l).choose l : ℝ) *
      (Rc ^ l * (l.factorial : ℝ) ^ 2) * Z ≤
    (ρ * Rc) ^ l * (((j + 1 : ℕ) : ℝ) * weight ρ (j + 1) * Z) := by
  have h := shifted_source_term ρ hρ j l (Rc ^ l * (l.factorial : ℝ) ^ 2) Z
    (by positivity) hZ
  have hw : weight ρ l * (Rc ^ l * (l.factorial : ℝ) ^ 2) = (ρ * Rc) ^ l := by
    unfold weight
    rw [mul_pow]
    field_simp [factorial_cast_ne_zero]
  simpa only [hw] using h

/-- A shifted Gevrey inverse estimate whose constant is independent of truncation.
The positive-order coefficient terms are absorbed, rather than accumulated with order. -/
theorem shifted_weighted_inverse (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (hM : 1 ≤ M) (hsmall : 4 * M * (ρ * Rc) ≤ 1)
    (N : ℕ) (A F Z : ℕ → ℝ) (_hF : ∀ n, 0 ≤ F n) (hZ : ∀ n, 0 ≤ Z n)
    (hA : ∀ l, 1 ≤ l → l ≤ N → A l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2)
    (hrec : ∀ n ≤ N, Z n ≤ M * (F n + ∑ l ∈ range n,
      (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1)))) :
    (∑ n ∈ range (N + 1), ((n + 1 : ℕ) : ℝ) * weight ρ (n + 1) * Z n) ≤
      2 * M * ∑ n ∈ range (N + 1), ((n + 1 : ℕ) : ℝ) * weight ρ (n + 1) * F n := by
  let v : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) * weight ρ (n + 1)
  have hv : ∀ n, 0 ≤ v n := fun n => mul_nonneg (Nat.cast_nonneg _) (weight_pos hρ _).le
  have hq : 0 ≤ ρ * Rc := mul_nonneg hρ.le hRc
  have hhalf : ρ * Rc ≤ 1 / 2 := by nlinarith
  have hcomm : (∑ n ∈ range (N + 1), v n * ∑ l ∈ range n,
      (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1))) ≤
      (2 * (ρ * Rc)) * ∑ j ∈ range (N + 1), v j * Z j := by
    calc
      _ = ∑ n ∈ range (N + 1), ∑ l ∈ range n,
          v n * (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1)) := by
        simp only [mul_sum, mul_assoc]
      _ ≤ ∑ n ∈ range (N + 1), ∑ l ∈ range n,
          (ρ * Rc) ^ (l + 1) * (v (n - (l + 1)) * Z (n - (l + 1))) := by
        apply sum_le_sum
        intro n hn
        apply sum_le_sum
        intro l hl
        have hln := mem_range.mp hl
        have hnN : n ≤ N := by have := mem_range.mp hn; omega
        have hcoeff := hA (l + 1) (by omega) (by omega)
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoeff
            (mul_nonneg (hv n) (Nat.cast_nonneg (n.choose (l + 1))))) (hZ (n - (l + 1)))
        have h2 := shifted_weight_kernel ρ Rc hρ hRc (n - (l + 1)) (l + 1)
          (Z (n - (l + 1))) (hZ _)
        have he : n - (l + 1) + (l + 1) = n := by omega
        dsimp [v] at h1 ⊢
        exact h1.trans (by simpa only [he] using h2)
      _ ≤ _ := geometric_lower_triangle (ρ * Rc) hq hhalf N
        (fun j => v j * Z j) (fun j => mul_nonneg (hv j) (hZ j))
  have hs := sum_le_sum (s := range (N + 1)) (fun n hn =>
    mul_le_mul_of_nonneg_left (hrec n (by have := mem_range.mp hn; omega)) (hv n))
  have hsumid : (∑ n ∈ range (N + 1), v n * (M * (F n + ∑ l ∈ range n,
      (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1))))) =
      M * ((∑ n ∈ range (N + 1), v n * F n) +
        ∑ n ∈ range (N + 1), v n * ∑ l ∈ range n,
          (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1))) := by
    simp only [mul_add, sum_add_distrib, mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [hsumid] at hs
  have hzsum : 0 ≤ ∑ n ∈ range (N + 1), v n * Z n :=
    sum_nonneg (fun n _ => mul_nonneg (hv n) (hZ n))
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hzsum
  have hcomm' := mul_le_mul_of_nonneg_left hcomm (show 0 ≤ M by linarith)
  change (∑ n ∈ range (N + 1), v n * Z n) ≤ 2 * M * ∑ n ∈ range (N + 1), v n * F n
  nlinarith

open EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerJetProductBounds

/-- The shifted weighted operator bound for the pressure actually constructed in L². -/
theorem pressure_shifted_weighted_bound (period : ℝ) [Fact (0 < period)]
    {directions : Fin 4 → LiftTangent} {s : ℕ}
    {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : CoefficientJet period directions s A) (J : SpatialJet period directions s f)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ inner ℝ (A.coefficient x v) v)
    (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M) (hcM : c⁻¹ ≤ M)
    (hsmall : 4 * M * (ρ * Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ s → boundLevel period K l ≤ majorant Rc 0 l) :
    (∑ n ∈ range (s + 1), ((n + 1 : ℕ) : ℝ) * weight ρ (n + 1) *
      levelNorm period (J.solvePressure K κ m c hc hpos) n) ≤
      2 * M * ∑ n ∈ range (s + 1), ((n + 1 : ℕ) : ℝ) * weight ρ (n + 1) *
        levelNorm period J n := by
  let P := J.solvePressure K κ m c hc hpos
  apply shifted_weighted_inverse ρ Rc M hρ hRc hM hsmall s
    (boundLevel period K) (levelNorm period J) (levelNorm period P)
    (fun _ => levelNorm_nonneg J) (fun _ => levelNorm_nonneg P)
  · intro l hl hs
    simpa only [majorant, Nat.add_zero] using hcoeff l hl hs
  · intro n hn
    apply (pressure_level_recurrence K J κ m c hc hpos hn).trans
    apply mul_le_mul_of_nonneg_right hcM
    apply add_nonneg (levelNorm_nonneg J)
    apply sum_nonneg
    intro l _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (boundLevel_nonneg K)) (levelNorm_nonneg P)

end EulerWeightedPressure

end

section

/-!
Partial verification of algebra in the sample's proposed Euler packet construction.
This file does not prove existence of an Euler packet or finite-time Euler blowup.
The equations assumed below are the finite-dimensional ODEs in the source, not
assumptions that assert the unproved PDE construction.
-/

namespace EulerPacketAlgebra

open Matrix

/-- The ray-amplitude pairing is conserved on the whole interval of the ODE. -/
theorem pairing_conserved {n : Type*} [Fintype n]
    (M : ℝ → Matrix n n ℝ) (m v : ℝ → n → ℝ) (a b : ℝ)
    (hm : ∀ t ∈ Set.Icc a b, m t ⬝ᵥ m t ≠ 0)
    (hmd : ∀ t ∈ Set.Icc a b, ∀ i, HasDerivAt (fun s => m s i)
      ((-(M t).transpose *ᵥ m t) i) t)
    (hvd : ∀ t ∈ Set.Icc a b, ∀ i, HasDerivAt (fun s => v s i)
      ((-(M t *ᵥ v t) + (2 * (m t ⬝ᵥ (M t *ᵥ v t)) /
        (m t ⬝ᵥ m t)) • m t) i) t) :
    ∀ t ∈ Set.Icc a b, m t ⬝ᵥ v t = m a ⬝ᵥ v a := by
  have hp : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => m s ⬝ᵥ v s) 0 t := by
    intro t ht
    apply (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hmd t ht i).mul (hvd t ht i))).congr_deriv
    rw [Finset.sum_add_distrib]
    change ((-(M t).transpose *ᵥ m t) ⬝ᵥ v t) +
      m t ⬝ᵥ (-(M t *ᵥ v t) + (2 * (m t ⬝ᵥ (M t *ᵥ v t)) /
        (m t ⬝ᵥ m t)) • m t) = 0
    rw [neg_mulVec, neg_dotProduct, dotProduct_add, dotProduct_neg, dotProduct_smul]
    rw [dotProduct_comm ((M t).transpose *ᵥ m t) (v t), dotProduct_transpose_mulVec]
    simp only [smul_eq_mul]
    field_simp [hm t ht]
    ring
  exact constant_of_has_deriv_right_zero
    (fun t ht => (hp t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hp t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)

/-- Equation (30), derived from the ideal two-component ODE with its actual coefficients. -/
theorem scalar_equation (β : ℝ) (U V : ℝ → ℝ)
    (hU : ∀ t, HasDerivAt U
      (-2 * V t + 2 * (β * t ^ 2) *
        (((β * t ^ 2) + β) * V t + (-2 * β * t) * U t) /
          (1 + (β * t ^ 2) ^ 2)) t)
    (hV : ∀ t, HasDerivAt V (-U t) t) (t : ℝ) :
    HasDerivAt (fun s => (1 + (β * s ^ 2) ^ 2) * deriv V s)
      (2 * (1 - β * (β * t ^ 2)) * V t) t := by
  have hv : deriv V = fun s => -U s := funext fun s => (hV s).deriv
  rw [hv]
  have hD : HasDerivAt (fun s : ℝ => 1 + (β * s ^ 2) ^ 2)
      (4 * β ^ 2 * t ^ 3) t := by
    apply (((((hasDerivAt_id t).fun_pow 2).const_mul β).fun_pow 2).const_add 1).congr_deriv
    dsimp
    ring
  have hd : 1 + (β * t ^ 2) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  apply (hD.mul (hU t).neg).congr_deriv
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- The inversion symmetry used after (30), including the derivative of the transformed solution. -/
theorem inversion_equation (β : ℝ) (V V₁ : ℝ → ℝ)
    (hV : ∀ x, x ≠ 0 → HasDerivAt V (V₁ x) x)
    (hV₁ : ∀ x, x ≠ 0 → HasDerivAt V₁
      (((2 / β - 2 * x ^ 2) * V x - 4 * x ^ 3 * V₁ x) / (1 + x ^ 4)) x)
    (y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun z => V z⁻¹ / z)
      (-V y⁻¹ / y ^ 2 - V₁ y⁻¹ / y ^ 3) y ∧
    HasDerivAt (fun z => (1 + z ^ 4) * (-V z⁻¹ / z ^ 2 - V₁ z⁻¹ / z ^ 3))
      ((2 / β - 2 * y ^ 2) * (V y⁻¹ / y)) y := by
  have hi := hasDerivAt_inv hy
  have h0 := (hV y⁻¹ (inv_ne_zero hy)).comp y hi
  have h1 := (hV₁ y⁻¹ (inv_ne_zero hy)).comp y hi
  have h2 := (hasDerivAt_id y).fun_pow 2
  have h3 := (hasDerivAt_id y).fun_pow 3
  have h4 := ((hasDerivAt_id y).fun_pow 4).const_add 1
  constructor
  · apply (h0.div (hasDerivAt_id y) hy).congr_deriv
    dsimp
    field_simp
    ring
  · apply (h4.mul ((h0.neg.div h2 (pow_ne_zero 2 hy)).sub
      (h1.div h3 (pow_ne_zero 3 hy)))).congr_deriv
    have hd : 1 + (y⁻¹) ^ 4 ≠ 0 := ne_of_gt (by positivity)
    dsimp
    field_simp
    ring

end EulerPacketAlgebra

end

section

/-!
Order estimates for the scalar ODE occurring in equation (30) of the proposed
Euler packet argument.  These are finite-dimensional ODE results only.
-/

namespace EulerPacketGrowth

open Set Filter Real
open scoped Topology

private theorem eventually_nonneg_right
    {f : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt f d x)
    (hx : 0 ≤ f x) (hboundary : f x = 0 → 0 < d) :
    ∀ᶠ y in 𝓝[>] x, 0 ≤ f y := by
  rcases hx.eq_or_lt with hx | hx
  · have hpos : 0 < d := hboundary hx.symm
    have hslope : ∀ᶠ y in 𝓝[>] x, 0 < slope f x y :=
      (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)) (Ioi_mem_nhds hpos)
    filter_upwards [hslope, self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field, ← hx] at hy
    have : 0 < y - x := sub_pos.mpr hxy
    simpa using ((div_pos_iff_of_pos_right this).mp hy).le
  · exact ((hd.continuousAt.eventually (Ioi_mem_nhds hx)).filter_mono
      nhdsWithin_le_nhds).mono fun _ hy => hy.le

/-- Two differentiable functions remain nonnegative if every boundary point
of the nonnegative quadrant has a strictly inward derivative. -/
theorem pair_nonneg_of_strict_boundary
    {f g df dg : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (dg t) t)
    (hf0 : 0 ≤ f 0) (hg0 : 0 ≤ g 0)
    (hboundary : ∀ t ∈ Ico 0 T, 0 ≤ f t → 0 ≤ g t →
      (f t = 0 → 0 < df t) ∧ (g t = 0 → 0 < dg t)) :
    ∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t := by
  let s : Set ℝ := {t | 0 ≤ f t ∧ 0 ≤ g t}
  have hfc : ContinuousOn f (Icc 0 T) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 T) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hs : IsClosed (s ∩ Icc 0 T) := by
    have hpair : ContinuousOn (fun t => (f t, g t)) (Icc 0 T) := hfc.prodMk hgc
    have hc : IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
      (isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_const continuous_snd)
    simpa [s, inter_comm] using
      hpair.preimage_isClosed_of_isClosed isClosed_Icc hc
  apply hs.Icc_subset_of_forall_exists_gt ⟨hf0, hg0⟩
  intro t ht y hy
  have hti : t ∈ Icc 0 T := Ico_subset_Icc_self ht.2
  have hb := hboundary t ht.2 ht.1.1 ht.1.2
  have he := (eventually_nonneg_right (hf t hti) ht.1.1 hb.1).and
    (eventually_nonneg_right (hg t hti) ht.1.2 hb.2)
  exact nonempty_of_mem (inter_mem he (Ioc_mem_nhdsGT hy))

/-- Positivity for a cooperative pair of differential inequalities.  The
nonnegative quadrant is invariant; positivity is not an additional hypothesis. -/
theorem cooperative_nonneg_of_bounded
    {f g df dg a b : ℝ → ℝ} {T K : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (dg t) t)
    (hf0 : 0 ≤ f 0) (hg0 : 0 ≤ g 0)
    (ha : ∀ t ∈ Icc 0 T, 0 ≤ a t ∧ a t ≤ K)
    (hb : ∀ t ∈ Icc 0 T, 0 ≤ b t ∧ b t ≤ K)
    (hdf : ∀ t ∈ Icc 0 T, a t * g t ≤ df t)
    (hdg : ∀ t ∈ Icc 0 T, b t * f t ≤ dg t) :
    ∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t := by
  have hpert : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc 0 T,
      0 ≤ f t + ε * exp ((K + 1) * t) ∧
        0 ≤ g t + ε * exp ((K + 1) * t) := by
    intro ε hε
    have hed : ∀ t : ℝ, HasDerivAt (fun s => ε * exp ((K + 1) * s))
        ((K + 1) * ε * exp ((K + 1) * t)) t := by
      intro t
      apply ((((hasDerivAt_id t).const_mul (K + 1)).exp).const_mul ε).congr_deriv
      dsimp
      ring
    apply pair_nonneg_of_strict_boundary
      (fun t ht => (hf t ht).add (hed t))
      (fun t ht => (hg t ht).add (hed t))
    · simpa using add_nonneg hf0 hε.le
    · simpa using add_nonneg hg0 hε.le
    · intro t ht hft hgt
      dsimp only [Pi.add_apply] at hft hgt ⊢
      have hti : t ∈ Icc 0 T := Ico_subset_Icc_self ht
      have hat := ha t hti
      have hbt := hb t hti
      have hεE : 0 < ε * exp ((K + 1) * t) := mul_pos hε (exp_pos _)
      constructor
      · intro _
        have hmul : a t * (-(ε * exp ((K + 1) * t))) ≤ a t * g t :=
          mul_le_mul_of_nonneg_left (by linarith) hat.1
        have hpos : 0 < (K + 1 - a t) * (ε * exp ((K + 1) * t)) :=
          mul_pos (by linarith [hat.2]) hεE
        linarith [hdf t hti]
      · intro _
        have hmul : b t * (-(ε * exp ((K + 1) * t))) ≤ b t * f t :=
          mul_le_mul_of_nonneg_left (by linarith) hbt.1
        have hpos : 0 < (K + 1 - b t) * (ε * exp ((K + 1) * t)) :=
          mul_pos (by linarith [hbt.2]) hεE
        linarith [hdg t hti]
  intro t ht
  have hE : exp ((K + 1) * t) ≠ 0 := ne_of_gt (exp_pos _)
  constructor
  · apply le_of_forall_pos_le_add
    intro ε hε
    simpa only [div_mul_cancel₀ _ hE] using
      (hpert (ε / exp ((K + 1) * t)) (div_pos hε (exp_pos _)) t ht).1
  · apply le_of_forall_pos_le_add
    intro ε hε
    simpa only [div_mul_cancel₀ _ hE] using
      (hpert (ε / exp ((K + 1) * t)) (div_pos hε (exp_pos _)) t ht).2

/-- A specialization of cooperative positivity with coefficient bound `2`. -/
theorem cooperative_nonneg
    {f g df dg a b : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (dg t) t)
    (hf0 : 0 ≤ f 0) (hg0 : 0 ≤ g 0)
    (ha : ∀ t ∈ Icc 0 T, 0 ≤ a t ∧ a t ≤ 2)
    (hb : ∀ t ∈ Icc 0 T, 0 ≤ b t ∧ b t ≤ 2)
    (hdf : ∀ t ∈ Icc 0 T, a t * g t ≤ df t)
    (hdg : ∀ t ∈ Icc 0 T, b t * f t ≤ dg t) :
    ∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t :=
  cooperative_nonneg_of_bounded hf hg hf0 hg0 ha hb hdf hdg

/-- The flux system `V' = F/D`, `F' = c V` dominates the constant-coefficient
system with `D = 2` and `c = 1`.  In particular, its solution is positive and
has a hyperbolic-cosine lower bound, for every nonnegative initial flux. -/
theorem cosh_lower_of_flux_system
    {V F D c : ℝ → ℝ} {T : ℝ}
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V (F t / D t) t)
    (hF : ∀ t ∈ Icc 0 T, HasDerivAt F (c t * V t) t)
    (hV0 : V 0 = 1) (hF0 : 0 ≤ F 0)
    (hD : ∀ t ∈ Icc 0 T, 1 ≤ D t ∧ D t ≤ 2)
    (hc : ∀ t ∈ Icc 0 T, 1 ≤ c t ∧ c t ≤ 2) :
    ∀ t ∈ Icc 0 T,
      cosh (t / √2) ≤ V t ∧ √2 * sinh (t / √2) ≤ F t := by
  have hspos : (0 : ℝ) < √2 := by positivity
  have hsne : (√2 : ℝ) ≠ 0 := ne_of_gt hspos
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcd : ∀ t : ℝ, HasDerivAt (fun s => cosh (s / √2))
      (sinh (t / √2) / √2) t := by
    intro t
    convert (((hasDerivAt_id t).div_const (√2 : ℝ)).cosh) using 1 <;> simp [div_eq_mul_inv]
  have hsd : ∀ t : ℝ, HasDerivAt (fun s => √2 * sinh (s / √2))
      (cosh (t / √2)) t := by
    intro t
    apply ((((hasDerivAt_id t).div_const (√2 : ℝ)).sinh).const_mul (√2 : ℝ)).congr_deriv
    dsimp
    field_simp
  have hcompare := cooperative_nonneg
    (f := fun t => V t - cosh (t / √2))
    (g := fun t => F t - √2 * sinh (t / √2))
    (df := fun t => F t / D t - sinh (t / √2) / √2)
    (dg := fun t => c t * V t - cosh (t / √2))
    (a := fun t => 1 / D t) (b := c)
    (fun t ht => (hV t ht).sub (hcd t))
    (fun t ht => (hF t ht).sub (hsd t))
    (by simp [hV0]) (by simpa using hF0)
    (fun t ht => by
      have hdt := hD t ht
      have hdpos : 0 < D t := lt_of_lt_of_le zero_lt_one hdt.1
      constructor
      · positivity
      · have : 1 / D t ≤ 1 := (div_le_one hdpos).mpr hdt.1
        linarith)
    (fun t ht => ⟨le_trans zero_le_one (hc t ht).1, (hc t ht).2⟩)
    (fun t ht => by
      have hdt := hD t ht
      have hdpos : 0 < D t := lt_of_lt_of_le zero_lt_one hdt.1
      have hsinh : 0 ≤ sinh (t / √2) :=
        sinh_nonneg_iff.mpr (div_nonneg ht.1 hspos.le)
      have hinv : 1 / (√2 : ℝ) ≤ √2 / D t := by
        apply (div_le_div_iff₀ hspos hdpos).mpr
        nlinarith [hdt.2]
      have hmul := mul_nonneg hsinh (sub_nonneg.mpr hinv)
      simp only [div_eq_mul_inv] at hmul ⊢
      nlinarith)
    (fun t ht => by
      have hmul := mul_nonneg (sub_nonneg.mpr (hc t ht).1)
        (cosh_pos (t / √2)).le
      nlinarith)
  intro t ht
  exact ⟨sub_nonneg.mp (hcompare t ht).1, sub_nonneg.mp (hcompare t ht).2⟩

/-- The precise cosine-hyperbolic growth comparison used after equation (30).
The initial derivative is allowed to be arbitrarily large and nonnegative. -/
theorem equation30_cosh_lower
    {β T : ℝ} {V V₁ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 2) (hT : 0 ≤ T)
    (hscale : β * T ^ 2 ≤ 1)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V (V₁ t) t)
    (hflux : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => (1 + (β * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - β * (β * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ t ∈ Icc 0 T,
      cosh (t / √2) ≤ V t ∧
      √2 * sinh (t / √2) ≤ (1 + (β * t ^ 2) ^ 2) * V₁ t := by
  have hcoeff : ∀ t ∈ Icc 0 T,
      0 ≤ β * t ^ 2 ∧ β * t ^ 2 ≤ 1 := by
    intro t ht
    have ht2 : t ^ 2 ≤ T ^ 2 := (sq_le_sq₀ ht.1 hT).mpr ht.2
    exact ⟨mul_nonneg hβ (sq_nonneg _),
      le_trans (mul_le_mul_of_nonneg_left ht2 hβ) hscale⟩
  apply cosh_lower_of_flux_system
    (D := fun t => 1 + (β * t ^ 2) ^ 2)
    (c := fun t => 2 * (1 - β * (β * t ^ 2)))
    (F := fun t => (1 + (β * t ^ 2) ^ 2) * V₁ t)
  · intro t ht
    apply (hV t ht).congr_deriv
    have hD : 1 + (β * t ^ 2) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp
  · exact hflux
  · exact hV0
  · simpa using hV₁0
  · intro t ht
    obtain ⟨hl, hu⟩ := hcoeff t ht
    constructor <;> nlinarith [sq_nonneg (β * t ^ 2)]
  · intro t ht
    obtain ⟨hl, hu⟩ := hcoeff t ht
    have hp : 0 ≤ β * (β * t ^ 2) := mul_nonneg hβ hl
    have hq : β * (β * t ^ 2) ≤ β := by nlinarith
    constructor <;> nlinarith

/-- Equation (30) gives positivity and a nonnegative derivative from the
initial conditions alone, throughout the pre-inversion interval. -/
theorem equation30_positive
    {β T : ℝ} {V V₁ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 2) (hT : 0 ≤ T)
    (hscale : β * T ^ 2 ≤ 1)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V (V₁ t) t)
    (hflux : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => (1 + (β * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - β * (β * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ t ∈ Icc 0 T, 0 < V t ∧ 0 ≤ V₁ t := by
  intro t ht
  obtain ⟨hcosh, hfluxlower⟩ :=
    equation30_cosh_lower hβ hβsmall hT hscale hV hflux hV0 hV₁0 t ht
  constructor
  · exact lt_of_lt_of_le (cosh_pos _) hcosh
  · have hsinh : 0 ≤ √2 * sinh (t / √2) :=
      mul_nonneg (sqrt_nonneg _)
        (sinh_nonneg_iff.mpr (div_nonneg ht.1 (sqrt_nonneg _)))
    have hprod : 0 ≤ (1 + (β * t ^ 2) ^ 2) * V₁ t := hsinh.trans hfluxlower
    exact nonneg_of_mul_nonneg_right hprod (by positivity)

/-- A convenient pure exponential consequence of the hyperbolic-cosine bound. -/
theorem exp_quarter_le_cosh {t : ℝ} (ht : 4 ≤ t) :
    exp (t / 4) ≤ cosh (t / √2) := by
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht
  have hspos : (0 : ℝ) < √2 := by positivity
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsle : (√2 : ℝ) ≤ 2 := by nlinarith [sqrt_nonneg (2 : ℝ)]
  have hexp : 2 ≤ exp (t / 4) := by linarith [add_one_le_exp (t / 4)]
  have harg : t / 4 + t / 4 ≤ t / √2 := by
    apply (le_div_iff₀ hspos).mpr
    have := mul_le_mul_of_nonneg_left hsle ht0
    nlinarith
  have hprod : exp (t / 4) * exp (t / 4) ≤ exp (t / √2) := by
    rw [← exp_add]
    exact exp_le_exp.mpr harg
  rw [cosh_eq]
  nlinarith [exp_pos (-(t / √2))]

/-- At `T = 1 / sqrt β`, equation (30) amplifies by at least
`exp (1 / (4 sqrt β))`, uniformly over every nonnegative initial derivative. -/
theorem equation30_endpoint_exponential
    {β : ℝ} {V V₁ : ℝ → ℝ}
    (hβ : 0 < β) (hβsmall : β ≤ 1 / 16)
    (hV : ∀ t ∈ Icc 0 (1 / √β), HasDerivAt V (V₁ t) t)
    (hflux : ∀ t ∈ Icc 0 (1 / √β),
      HasDerivAt (fun s => (1 + (β * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - β * (β * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    exp (1 / (4 * √β)) ≤ V (1 / √β) := by
  have hspos : 0 < √β := sqrt_pos.mpr hβ
  have hsne : √β ≠ 0 := ne_of_gt hspos
  have hsq : (√β) ^ 2 = β := sq_sqrt hβ.le
  have hT : 0 ≤ 1 / √β := by positivity
  have hscale : β * (1 / √β) ^ 2 ≤ 1 := by
    have : β * (1 / √β) ^ 2 = 1 := by
      field_simp
      exact hsq.symm
    exact this.le
  have hT4 : 4 ≤ 1 / √β := by
    apply (le_div_iff₀ hspos).mpr
    nlinarith
  have hg := (equation30_cosh_lower hβ.le (by linarith) hT hscale hV hflux hV0 hV₁0
    (1 / √β) ⟨hT, le_rfl⟩).1
  have he := exp_quarter_le_cosh hT4
  have heq : (1 / √β) / 4 = 1 / (4 * √β) := by ring
  rw [heq] at he
  exact he.trans hg

/-- Nonnegative initial values give componentwise lower bounds for a
cooperative flux system, with no smallness restriction on the coefficients. -/
theorem flux_lower_initial
    {V F D c : ℝ → ℝ} {T K : ℝ}
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V (F t / D t) t)
    (hF : ∀ t ∈ Icc 0 T, HasDerivAt F (c t * V t) t)
    (hV0 : 0 ≤ V 0) (hF0 : 0 ≤ F 0)
    (hD : ∀ t ∈ Icc 0 T, 0 ≤ 1 / D t ∧ 1 / D t ≤ K)
    (hc : ∀ t ∈ Icc 0 T, 0 ≤ c t ∧ c t ≤ K) :
    ∀ t ∈ Icc 0 T, V 0 ≤ V t ∧ F 0 ≤ F t := by
  have hp := cooperative_nonneg_of_bounded
    (f := fun t => V t - V 0) (g := fun t => F t - F 0)
    (df := fun t => F t / D t) (dg := fun t => c t * V t)
    (a := fun t => 1 / D t) (b := c)
    (fun t ht => (hV t ht).sub_const (V 0))
    (fun t ht => (hF t ht).sub_const (F 0))
    (by simp) (by simp) hD hc
    (fun t ht => by
      have hp := mul_nonneg (hD t ht).1 hF0
      simp only [div_eq_mul_inv] at hp ⊢
      nlinarith)
    (fun t ht => by nlinarith [mul_nonneg (hc t ht).1 hV0])
  intro t ht
  exact ⟨sub_nonneg.mp (hp t ht).1, sub_nonneg.mp (hp t ht).2⟩

/-- The inverted equation preserves positive `f` and negative `f'` when it is
integrated from `y = 1` towards smaller nonnegative `y`. -/
theorem inversion_positive
    {β a : ℝ} {f f₁ : ℝ → ℝ}
    (hβ : 0 < β) (hβsmall : β ≤ 1) (ha : 0 ≤ a)
    (hf : ∀ y ∈ Icc a 1, HasDerivAt f (f₁ y) y)
    (hflux : ∀ y ∈ Icc a 1, HasDerivAt (fun z => (1 + z ^ 4) * f₁ z)
      ((2 / β - 2 * y ^ 2) * f y) y)
    (hf1 : 0 < f 1) (hf₁1 : f₁ 1 < 0) :
    ∀ y ∈ Icc a 1, f 1 ≤ f y ∧ 0 < f y ∧ f₁ y < 0 := by
  have htwo : (2 : ℝ) ≤ 2 / β := (le_div_iff₀ hβ).mpr (by nlinarith)
  have hmirror : ∀ t ∈ Icc 0 (1 - a), 1 - t ∈ Icc a 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hp := flux_lower_initial
    (V := fun t => f (1 - t))
    (F := fun t => -((1 + (1 - t) ^ 4) * f₁ (1 - t)))
    (D := fun t => 1 + (1 - t) ^ 4)
    (c := fun t => 2 / β - 2 * (1 - t) ^ 2)
    (T := 1 - a) (K := 2 / β + 1)
    (fun t ht => by
      apply ((hf (1 - t) (hmirror t ht)).comp t
        ((hasDerivAt_id t).const_sub 1)).congr_deriv
      have hd : 1 + (1 - t) ^ 4 ≠ 0 := ne_of_gt (by positivity)
      field_simp)
    (fun t ht => by
      apply (((hflux (1 - t) (hmirror t ht)).comp t
        ((hasDerivAt_id t).const_sub 1)).neg).congr_deriv
      ring)
    (by simpa using hf1.le)
    (by norm_num; linarith)
    (fun t ht => by
      have hdpos : 0 < 1 + (1 - t) ^ 4 := by positivity
      have hdinv : 1 / (1 + (1 - t) ^ 4) ≤ 1 :=
        (div_le_one hdpos).mpr (by
          have : 0 ≤ (1 - t) ^ 4 := by positivity
          linarith)
      exact ⟨by positivity, by linarith⟩)
    (fun t ht => by
      obtain ⟨hyl, hyu⟩ := hmirror t ht
      have hy0 : 0 ≤ 1 - t := le_trans ha hyl
      have hy2 : (1 - t) ^ 2 ≤ 1 := by nlinarith
      constructor <;> nlinarith [sq_nonneg (1 - t)])
  intro y hy
  have htime : 1 - y ∈ Icc 0 (1 - a) := by constructor <;> linarith [hy.1, hy.2]
  have hp' := hp (1 - y) htime
  have hrefl : 1 - (1 - y) = y := by ring
  simp only [sub_zero, hrefl, one_pow, one_add_one_eq_two] at hp'
  refine ⟨hp'.1, hf1.trans_le hp'.1, ?_⟩
  have hpositive : 0 < -((1 + y ^ 4) * f₁ y) := lt_of_lt_of_le (by linarith) hp'.2
  have hnegative : (1 + y ^ 4) * f₁ y < 0 := by linarith
  exact neg_of_mul_neg_right hnegative (by positivity)

/-- A uniform Riccati upper bound that does not depend on the finite initial
value: a solution of `l' ≤ 2 - l²` obeys `l(t) ≤ 2 + 1/t` for `t > 0`. -/
theorem riccati_upper_bound
    {l dl : ℝ → ℝ} {T : ℝ}
    (hl : ∀ t ∈ Icc 0 T, HasDerivAt l (dl t) t)
    (hineq : ∀ t ∈ Ico 0 T, dl t ≤ 2 - (l t) ^ 2) :
    ∀ t ∈ Ioc 0 T, l t ≤ 2 + 1 / t := by
  have hp : ∀ t ∈ Icc 0 T, t * l t ≤ 1 + 2 * t := by
    apply image_le_of_deriv_right_lt_deriv_boundary
      (f := fun t => t * l t) (f' := fun t => l t + t * dl t)
      (B := fun t => 1 + 2 * t) (B' := fun _ => 2)
    · intro t ht
      exact ((hasDerivAt_id t).mul (hl t ht)).continuousAt.continuousWithinAt
    · intro t ht
      convert! ((hasDerivAt_id t).mul (hl t (Ico_subset_Icc_self ht))).hasDerivWithinAt using 1
      simp
    · norm_num
    · intro t
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
    · intro t ht hboundary
      have htpos : 0 < t := by
        rcases ht.1.eq_or_lt with htzero | htpos
        · rw [← htzero] at hboundary
          norm_num at hboundary
        · exact htpos
      have hmul := mul_le_mul_of_nonneg_left (hineq t ht) (sq_nonneg t)
      have hsq := congrArg (fun x : ℝ => x ^ 2) hboundary
      apply (mul_lt_mul_iff_right₀ htpos).mp
      nlinarith
  intro t ht
  have htp := hp t ⟨ht.1.le, ht.2⟩
  calc
    l t = (t * l t) / t := by field_simp [ne_of_gt ht.1]
    _ ≤ (1 + 2 * t) / t := div_le_div_of_nonneg_right htp ht.1.le
    _ = 2 + 1 / t := by field_simp [ne_of_gt ht.1]; ring

/-- Recovering the ordinary second derivative from the differentiated flux. -/
theorem equation30_second_derivative
    {β t : ℝ} {V V₁ : ℝ → ℝ}
    (hflux : HasDerivAt (fun s => (1 + (β * s ^ 2) ^ 2) * V₁ s)
      (2 * (1 - β * (β * t ^ 2)) * V t) t) :
    HasDerivAt V₁
      ((2 * (1 - β * (β * t ^ 2)) * V t - 4 * β ^ 2 * t ^ 3 * V₁ t) /
        (1 + (β * t ^ 2) ^ 2)) t := by
  have hD : HasDerivAt (fun s : ℝ => 1 + (β * s ^ 2) ^ 2)
      (4 * β ^ 2 * t ^ 3) t := by
    apply (((((hasDerivAt_id t).fun_pow 2).const_mul β).fun_pow 2).const_add 1).congr_deriv
    dsimp
    ring
  have hDne : ∀ s : ℝ, 1 + (β * s ^ 2) ^ 2 ≠ 0 := fun _ => ne_of_gt (by positivity)
  have hq := hflux.div hD (hDne t)
  convert! hq using 1
  · ext s
    change V₁ s = ((1 + (β * s ^ 2) ^ 2) * V₁ s) / (1 + (β * s ^ 2) ^ 2)
    field_simp [hDne s]
  · field_simp

/-- The logarithmic derivative in equation (30) is uniformly bounded away
from the initial time, independently of the initial nonnegative slope. -/
theorem equation30_log_derivative_upper
    {β T : ℝ} {V V₁ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 2) (hT : 0 ≤ T)
    (hscale : β * T ^ 2 ≤ 1)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V (V₁ t) t)
    (hflux : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => (1 + (β * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - β * (β * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ t ∈ Ioc 0 T, V₁ t / V t ≤ 2 + 1 / t := by
  have hp := equation30_positive hβ hβsmall hT hscale hV hflux hV0 hV₁0
  let dl : ℝ → ℝ := fun t =>
    2 * (1 - β * (β * t ^ 2)) / (1 + (β * t ^ 2) ^ 2) -
      (4 * β ^ 2 * t ^ 3 / (1 + (β * t ^ 2) ^ 2)) * (V₁ t / V t) -
      (V₁ t / V t) ^ 2
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => V₁ t / V t) (dl t) t := by
    intro t ht
    have hVne : V t ≠ 0 := ne_of_gt (hp t ht).1
    have hDne : 1 + (β * t ^ 2) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    apply ((equation30_second_derivative (hflux t ht)).div (hV t ht) hVne).congr_deriv
    dsimp [dl]
    field_simp
  apply riccati_upper_bound hd
  intro t ht
  have hti : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  have hDpos : 0 < 1 + (β * t ^ 2) ^ 2 := by positivity
  have hDge : 1 ≤ 1 + (β * t ^ 2) ^ 2 := by nlinarith [sq_nonneg (β * t ^ 2)]
  have hcub : 2 * (1 - β * (β * t ^ 2)) ≤ 2 := by
    nlinarith [mul_nonneg hβ (mul_nonneg hβ (sq_nonneg t))]
  have hquot : 2 * (1 - β * (β * t ^ 2)) / (1 + (β * t ^ 2) ^ 2) ≤ 2 := by
    apply (div_le_iff₀ hDpos).mpr
    linarith
  have ht0 : 0 ≤ t := ht.1
  have hcoef : 0 ≤ 4 * β ^ 2 * t ^ 3 / (1 + (β * t ^ 2) ^ 2) := by positivity
  have hlog : 0 ≤ V₁ t / V t := div_nonneg (hp t hti).2 (hp t hti).1.le
  dsimp [dl]
  nlinarith [mul_nonneg hcoef hlog]

/-- A coarse Riccati upper barrier for the inverted equation. -/
theorem riccati_le_four
    {z a b : ℝ → ℝ} {T : ℝ}
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (a t - (z t) ^ 2 + b t * z t) t)
    (hz0 : z 0 ≤ 4)
    (ha : ∀ t ∈ Ico 0 T, a t ≤ 2)
    (hb : ∀ t ∈ Ico 0 T, b t ≤ 1) :
    ∀ t ∈ Icc 0 T, z t ≤ 4 := by
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := z) (f' := fun t => a t - (z t) ^ 2 + b t * z t)
    (B := fun _ => 4) (B' := fun _ => 0)
    (fun t ht => (hz t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    hz0 (fun t => hasDerivAt_const t 4)
  intro t ht hboundary
  rw [hboundary]
  linarith [ha t ht, hb t ht]

/-- Quantitative tracking of the stable positive Riccati branch.  This
abstract estimate is applied below with `μ = sqrt(2/(1+y^4))`; all constants
are explicit and do not involve the initial nonnegative slope. -/
theorem riccati_tracking
    {z μ dz dμ : ℝ → ℝ} {T ε : ℝ}
    (hε : 0 < ε)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (dz t) t)
    (hμ : ∀ t ∈ Icc 0 T, HasDerivAt μ (dμ t) t)
    (hzrange : ∀ t ∈ Icc 0 T, 0 ≤ z t ∧ z t ≤ 4)
    (hμrange : ∀ t ∈ Icc 0 T, 1 ≤ μ t ∧ μ t ≤ 2)
    (hres : ∀ t ∈ Ico 0 T, |dz t - ((μ t) ^ 2 - (z t) ^ 2)| ≤ 20 * ε)
    (hμderiv : ∀ t ∈ Ico 0 T, |dμ t| ≤ 4 * ε) :
    ∀ t ∈ Icc 0 T, |z t - μ t| ≤ 6 * exp (-t) + 48 * ε := by
  have hBd : ∀ t : ℝ, HasDerivAt (fun s => 6 * exp (-s) + 48 * ε)
      (-6 * exp (-t)) t := by
    intro t
    apply (((hasDerivAt_id t).neg.exp.const_mul 6).add_const (48 * ε)).congr_deriv
    dsimp
    ring
  have hBpos : ∀ t : ℝ, 0 ≤ 6 * exp (-t) + 48 * ε := by
    intro t
    positivity
  by_cases hT : 0 ≤ T
  · have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hupper : ∀ t ∈ Icc 0 T, z t - μ t ≤ 6 * exp (-t) + 48 * ε := by
      apply image_le_of_deriv_right_lt_deriv_boundary
        (f := fun t => z t - μ t) (f' := fun t => dz t - dμ t)
        (B := fun t => 6 * exp (-t) + 48 * ε) (B' := fun t => -6 * exp (-t))
        (fun t ht => ((hz t ht).sub (hμ t ht)).continuousAt.continuousWithinAt)
        (fun t ht => ((hz t (Ico_subset_Icc_self ht)).sub
          (hμ t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
        (by norm_num; linarith [(hzrange 0 hzero).2, (hμrange 0 hzero).1]) hBd
      intro t ht hboundary
      have hti := Ico_subset_Icc_self ht
      have hsum : 1 ≤ z t + μ t := by linarith [(hzrange t hti).1, (hμrange t hti).1]
      have hprod := mul_nonneg (sub_nonneg.mpr hsum) (hBpos t)
      obtain ⟨hrlo, hrhi⟩ := abs_le.mp (hres t ht)
      obtain ⟨hμlo, hμhi⟩ := abs_le.mp (hμderiv t ht)
      nlinarith
    have hlower : ∀ t ∈ Icc 0 T, μ t - z t ≤ 6 * exp (-t) + 48 * ε := by
      apply image_le_of_deriv_right_lt_deriv_boundary
        (f := fun t => μ t - z t) (f' := fun t => dμ t - dz t)
        (B := fun t => 6 * exp (-t) + 48 * ε) (B' := fun t => -6 * exp (-t))
        (fun t ht => ((hμ t ht).sub (hz t ht)).continuousAt.continuousWithinAt)
        (fun t ht => ((hμ t (Ico_subset_Icc_self ht)).sub
          (hz t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
        (by norm_num; linarith [(hzrange 0 hzero).1, (hμrange 0 hzero).2]) hBd
      intro t ht hboundary
      have hti := Ico_subset_Icc_self ht
      have hsum : 1 ≤ z t + μ t := by linarith [(hzrange t hti).1, (hμrange t hti).1]
      have hprod := mul_nonneg (sub_nonneg.mpr hsum) (hBpos t)
      obtain ⟨hrlo, hrhi⟩ := abs_le.mp (hres t ht)
      obtain ⟨hμlo, hμhi⟩ := abs_le.mp (hμderiv t ht)
      nlinarith
    intro t ht
    exact abs_le.mpr ⟨by linarith [hlower t ht], hupper t ht⟩
  · intro t ht
    exact False.elim (hT (le_trans ht.1 ht.2))

/-- After time `1/(2ε)` the Riccati tracking error is at most `60ε`. -/
theorem riccati_tracking_after_layer
    {z μ dz dμ : ℝ → ℝ} {T ε : ℝ}
    (hε : 0 < ε)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (dz t) t)
    (hμ : ∀ t ∈ Icc 0 T, HasDerivAt μ (dμ t) t)
    (hzrange : ∀ t ∈ Icc 0 T, 0 ≤ z t ∧ z t ≤ 4)
    (hμrange : ∀ t ∈ Icc 0 T, 1 ≤ μ t ∧ μ t ≤ 2)
    (hres : ∀ t ∈ Ico 0 T, |dz t - ((μ t) ^ 2 - (z t) ^ 2)| ≤ 20 * ε)
    (hμderiv : ∀ t ∈ Ico 0 T, |dμ t| ≤ 4 * ε) :
    ∀ t ∈ Icc 0 T, 1 / (2 * ε) ≤ t → |z t - μ t| ≤ 60 * ε := by
  intro t ht hlayer
  have htime : 1 ≤ 2 * ε * t := by
    have := (div_le_iff₀ (show 0 < 2 * ε by positivity)).mp hlayer
    nlinarith
  have hexp : exp (-t) ≤ 2 * ε := by
    rw [exp_neg]
    rw [← one_div]
    apply (div_le_iff₀ (exp_pos _)).mpr
    have hm := mul_le_mul_of_nonneg_left (add_one_le_exp t) (show 0 ≤ 2 * ε by positivity)
    nlinarith
  have htrack := riccati_tracking hε hz hμ hzrange hμrange hres hμderiv t ht
  linarith

/-- The positive stationary branch of the rescaled inverted Riccati equation. -/
noncomputable def riccatiRoot (ε t : ℝ) : ℝ :=
  sqrt (2 / (1 + (1 - ε * t) ^ 4))

/-- Its derivative as the spatial coordinate `y = 1 - εt` decreases. -/
noncomputable def riccatiRootDeriv (ε t : ℝ) : ℝ :=
  4 * ε * (1 - ε * t) ^ 3 /
    ((1 + (1 - ε * t) ^ 4) ^ 2 * riccatiRoot ε t)

theorem hasDerivAt_riccatiRoot (ε t : ℝ) :
    HasDerivAt (riccatiRoot ε) (riccatiRootDeriv ε t) t := by
  have hy : HasDerivAt (fun s : ℝ => 1 - ε * s) (-ε) t := by
    simpa using ((hasDerivAt_id t).const_mul ε).const_sub 1
  have hdne : 1 + (1 - ε * t) ^ 4 ≠ 0 := ne_of_gt (by positivity)
  have hqpos : 0 < 2 / (1 + (1 - ε * t) ^ 4) := by positivity
  have hq : HasDerivAt (fun s => 2 / (1 + (1 - ε * s) ^ 4))
      (8 * ε * (1 - ε * t) ^ 3 / (1 + (1 - ε * t) ^ 4) ^ 2) t := by
    apply ((hasDerivAt_const t 2).div ((hy.fun_pow 4).const_add 1) hdne).congr_deriv
    dsimp
    field_simp
    ring
  apply (hq.sqrt (ne_of_gt hqpos)).congr_deriv
  dsimp [riccatiRootDeriv, riccatiRoot]
  field_simp [hdne, ne_of_gt (sqrt_pos.mpr hqpos)]
  ring

theorem riccatiRoot_bounds {ε t : ℝ}
    (hy : 0 ≤ 1 - ε * t ∧ 1 - ε * t ≤ 1) :
    1 ≤ riccatiRoot ε t ∧ riccatiRoot ε t ≤ 2 := by
  have hy4 : (1 - ε * t) ^ 4 ≤ 1 := by
    simpa using pow_le_pow_left₀ hy.1 hy.2 4
  have hdpos : 0 < 1 + (1 - ε * t) ^ 4 := by positivity
  have hdge : 1 ≤ 1 + (1 - ε * t) ^ 4 := by
    have : 0 ≤ (1 - ε * t) ^ 4 := by positivity
    linarith
  constructor
  · apply one_le_sqrt.mpr
    apply (le_div_iff₀ hdpos).mpr
    linarith
  · apply sqrt_le_iff.mpr
    constructor
    · norm_num
    · apply (div_le_iff₀ hdpos).mpr
      nlinarith

theorem riccatiRootDeriv_bounds {ε t : ℝ} (hε : 0 ≤ ε)
    (hy : 0 ≤ 1 - ε * t ∧ 1 - ε * t ≤ 1) :
    0 ≤ riccatiRootDeriv ε t ∧ riccatiRootDeriv ε t ≤ 4 * ε := by
  have hμ := riccatiRoot_bounds hy
  have hy0 := hy.1
  have hy3 : (1 - ε * t) ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hy.1 hy.2 3
  have hdge : 1 ≤ 1 + (1 - ε * t) ^ 4 := by
    have : 0 ≤ (1 - ε * t) ^ 4 := by positivity
    linarith
  have hDsq : 1 ≤ (1 + (1 - ε * t) ^ 4) ^ 2 := by nlinarith
  have hden : 1 ≤ (1 + (1 - ε * t) ^ 4) ^ 2 * riccatiRoot ε t :=
    hDsq.trans (le_mul_of_one_le_right (sq_nonneg _) hμ.1)
  have hdenpos : 0 < (1 + (1 - ε * t) ^ 4) ^ 2 * riccatiRoot ε t := by linarith
  constructor
  · exact div_nonneg (by positivity) hdenpos.le
  · apply (div_le_iff₀ hdenpos).mpr
    exact mul_le_mul_of_nonneg_left (hy3.trans hden) (by positivity)

/-- Right-hand side of the inverted Riccati equation in the fast coordinate
`t = (1-y)/ε`, where `ε = sqrt β`. -/
noncomputable def invertedRiccati (ε t z : ℝ) : ℝ :=
  (2 - 2 * ε ^ 2 * (1 - ε * t) ^ 2) / (1 + (1 - ε * t) ^ 4) - z ^ 2 +
    (4 * ε * (1 - ε * t) ^ 3 / (1 + (1 - ε * t) ^ 4)) * z

/-- Explicit form of the uniform `O(sqrt β)` Riccati estimate in (31).
This theorem uses the exact rescaled ODE and an initial bound of `4`; the
preceding logarithmic-derivative estimate supplies that bound independently
of the nonnegative initial slope. -/
theorem inverted_riccati_squared_error
    {ε T : ℝ} {z : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hscale : ε * T ≤ 1)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (invertedRiccati ε t (z t)) t)
    (hz0 : z 0 ≤ 4) (hzn : ∀ t ∈ Icc 0 T, 0 ≤ z t) :
    ∀ t ∈ Icc 0 T, 1 / (2 * ε) ≤ t →
      |(z t) ^ 2 - 2 / (1 + (1 - ε * t) ^ 4)| ≤ 360 * ε := by
  have hy : ∀ t ∈ Icc 0 T, 0 ≤ 1 - ε * t ∧ 1 - ε * t ≤ 1 := by
    intro t ht
    have hu := mul_le_mul_of_nonneg_left ht.2 hε.le
    have hl := mul_nonneg hε.le ht.1
    constructor <;> linarith
  have hcoeff : ∀ t ∈ Icc 0 T,
      (2 - 2 * ε ^ 2 * (1 - ε * t) ^ 2) / (1 + (1 - ε * t) ^ 4) ≤ 2 ∧
      0 ≤ 4 * ε * (1 - ε * t) ^ 3 / (1 + (1 - ε * t) ^ 4) ∧
      4 * ε * (1 - ε * t) ^ 3 / (1 + (1 - ε * t) ^ 4) ≤ 4 * ε := by
    intro t ht
    have hyt := hy t ht
    have hy0 := hyt.1
    have hy3 : (1 - ε * t) ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ hyt.1 hyt.2 3
    have hdge : 1 ≤ 1 + (1 - ε * t) ^ 4 := by
      have : 0 ≤ (1 - ε * t) ^ 4 := by positivity
      linarith
    have hdpos : 0 < 1 + (1 - ε * t) ^ 4 := by positivity
    refine ⟨?_, by positivity, ?_⟩
    · apply (div_le_iff₀ hdpos).mpr
      nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (1 - ε * t))]
    · apply (div_le_iff₀ hdpos).mpr
      exact mul_le_mul_of_nonneg_left (hy3.trans hdge) (by positivity)
  have hzfour : ∀ t ∈ Icc 0 T, z t ≤ 4 := by
    apply riccati_le_four hz hz0
    · intro t ht
      exact (hcoeff t (Ico_subset_Icc_self ht)).1
    · intro t ht
      linarith [(hcoeff t (Ico_subset_Icc_self ht)).2.2]
  have hzrange : ∀ t ∈ Icc 0 T, 0 ≤ z t ∧ z t ≤ 4 :=
    fun t ht => ⟨hzn t ht, hzfour t ht⟩
  have hres : ∀ t ∈ Ico 0 T,
      |invertedRiccati ε t (z t) - ((riccatiRoot ε t) ^ 2 - (z t) ^ 2)| ≤ 20 * ε := by
    intro t ht
    have hti := Ico_subset_Icc_self ht
    have hyt := hy t hti
    have hy0 := hyt.1
    have hy2 : (1 - ε * t) ^ 2 ≤ 1 := by nlinarith [hyt.1, hyt.2]
    have hdge : 1 ≤ 1 + (1 - ε * t) ^ 4 := by
      have : 0 ≤ (1 - ε * t) ^ 4 := by positivity
      linarith
    have hdpos : 0 < 1 + (1 - ε * t) ^ 4 := by positivity
    have hqnonneg : 0 ≤ 2 * ε ^ 2 * (1 - ε * t) ^ 2 / (1 + (1 - ε * t) ^ 4) := by positivity
    have hqupper : 2 * ε ^ 2 * (1 - ε * t) ^ 2 / (1 + (1 - ε * t) ^ 4) ≤ 2 * ε ^ 2 := by
      apply (div_le_iff₀ hdpos).mpr
      exact mul_le_mul_of_nonneg_left (hy2.trans hdge) (by positivity)
    have hbn := (hcoeff t hti).2.1
    have hbu := (hcoeff t hti).2.2
    have hmulnonneg := mul_nonneg hbn (hzn t hti)
    have hmulupper :
        (4 * ε * (1 - ε * t) ^ 3 / (1 + (1 - ε * t) ^ 4)) * z t ≤ 16 * ε := by
      have hm := mul_le_mul hbu (hzfour t hti) (hzn t hti) (show 0 ≤ 4 * ε by positivity)
      nlinarith
    have hsquare : (riccatiRoot ε t) ^ 2 = 2 / (1 + (1 - ε * t) ^ 4) :=
      sq_sqrt (by positivity)
    have heq : invertedRiccati ε t (z t) - ((riccatiRoot ε t) ^ 2 - (z t) ^ 2) =
        -(2 * ε ^ 2 * (1 - ε * t) ^ 2 / (1 + (1 - ε * t) ^ 4)) +
          (4 * ε * (1 - ε * t) ^ 3 / (1 + (1 - ε * t) ^ 4)) * z t := by
      rw [hsquare]
      unfold invertedRiccati
      field_simp
      ring
    rw [heq]
    apply abs_le.mpr
    constructor <;> nlinarith
  have hμderiv : ∀ t ∈ Ico 0 T, |riccatiRootDeriv ε t| ≤ 4 * ε := by
    intro t ht
    have hp := riccatiRootDeriv_bounds hε.le (hy t (Ico_subset_Icc_self ht))
    rw [abs_of_nonneg hp.1]
    exact hp.2
  intro t ht hlayer
  have htrack := riccati_tracking_after_layer hε hz
    (fun s _ => hasDerivAt_riccatiRoot ε s) hzrange
    (fun s hs => riccatiRoot_bounds (hy s hs)) hres hμderiv t ht hlayer
  have hμrange := riccatiRoot_bounds (hy t ht)
  have hsum : |z t + riccatiRoot ε t| ≤ 6 := by
    rw [abs_of_nonneg (by linarith [hzn t ht])]
    linarith [hzfour t ht]
  have hsquare : (riccatiRoot ε t) ^ 2 = 2 / (1 + (1 - ε * t) ^ 4) :=
    sq_sqrt (by positivity)
  rw [← hsquare, sq_sub_sq, abs_mul]
  have hm := mul_le_mul htrack hsum (abs_nonneg _) (show 0 ≤ 60 * ε by positivity)
  nlinarith

/-- The second derivative of a solution of the inverted scalar equation. -/
theorem inversion_second_derivative
    {β y : ℝ} {f f₁ : ℝ → ℝ}
    (hflux : HasDerivAt (fun z => (1 + z ^ 4) * f₁ z)
      ((2 / β - 2 * y ^ 2) * f y) y) :
    HasDerivAt f₁ (((2 / β - 2 * y ^ 2) * f y - 4 * y ^ 3 * f₁ y) /
      (1 + y ^ 4)) y := by
  have hD : HasDerivAt (fun z : ℝ => 1 + z ^ 4) (4 * y ^ 3) y := by
    convert! ((hasDerivAt_id y).fun_pow 4).const_add 1 using 1
    norm_num
  have hDne : ∀ z : ℝ, 1 + z ^ 4 ≠ 0 := fun _ => ne_of_gt (by positivity)
  have hq := hflux.div hD (hDne y)
  convert! hq using 1
  · ext z
    change f₁ z = ((1 + z ^ 4) * f₁ z) / (1 + z ^ 4)
    field_simp [hDne z]
  · field_simp

/-- The exact Riccati equation after the substitutions
`y = 1-εt` and `z = -ε f'/f`. -/
theorem hasDerivAt_inverted_logderivative
    {ε t : ℝ} {f f₁ : ℝ → ℝ}
    (hε : ε ≠ 0) (hfpos : f (1 - ε * t) ≠ 0)
    (hf : HasDerivAt f (f₁ (1 - ε * t)) (1 - ε * t))
    (hflux : HasDerivAt (fun y => (1 + y ^ 4) * f₁ y)
      ((2 / ε ^ 2 - 2 * (1 - ε * t) ^ 2) * f (1 - ε * t)) (1 - ε * t)) :
    HasDerivAt (fun s => -ε * f₁ (1 - ε * s) / f (1 - ε * s))
      (invertedRiccati ε t (-ε * f₁ (1 - ε * t) / f (1 - ε * t))) t := by
  have hy : HasDerivAt (fun s : ℝ => 1 - ε * s) (-ε) t := by
    simpa using ((hasDerivAt_id t).const_mul ε).const_sub 1
  have hDne : 1 + (1 - ε * t) ^ 4 ≠ 0 := ne_of_gt (by positivity)
  have hd := (((inversion_second_derivative hflux).comp t hy).const_mul (-ε)).div
    (hf.comp t hy) hfpos
  apply hd.congr_deriv
  dsimp [invertedRiccati]
  field_simp
  ring

/-- The uniform Riccati estimate directly for solutions of the inverted
scalar equation.  Positivity on the interval follows from the endpoint
conditions; it is not assumed. -/
theorem inversion_riccati_error
    {ε a : ℝ} {f f₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (ha : 0 ≤ a)
    (hf : ∀ y ∈ Icc a 1, HasDerivAt f (f₁ y) y)
    (hflux : ∀ y ∈ Icc a 1, HasDerivAt (fun z => (1 + z ^ 4) * f₁ z)
      ((2 / ε ^ 2 - 2 * y ^ 2) * f y) y)
    (hf1 : 0 < f 1) (hf₁1 : f₁ 1 < 0)
    (hinit : -ε * f₁ 1 / f 1 ≤ 4) :
    ∀ y ∈ Icc a (1 / 2),
      |(-ε * f₁ y / f y) ^ 2 - 2 / (1 + y ^ 4)| ≤ 360 * ε := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hp := inversion_positive (sq_pos_of_pos hε) (by nlinarith : ε ^ 2 ≤ 1)
    ha hf hflux hf1 hf₁1
  have hmirror : ∀ t ∈ Icc 0 ((1 - a) / ε), 1 - ε * t ∈ Icc a 1 := by
    intro t ht
    have hu : ε * t ≤ 1 - a := by
      have := (le_div_iff₀ hε).mp ht.2
      nlinarith
    have hl := mul_nonneg hε.le ht.1
    constructor <;> linarith
  have hscale : ε * ((1 - a) / ε) ≤ 1 := by
    field_simp
    linarith
  have hz : ∀ t ∈ Icc 0 ((1 - a) / ε),
      HasDerivAt (fun s => -ε * f₁ (1 - ε * s) / f (1 - ε * s))
        (invertedRiccati ε t (-ε * f₁ (1 - ε * t) / f (1 - ε * t))) t := by
    intro t ht
    exact hasDerivAt_inverted_logderivative hεne
      (ne_of_gt (hp (1 - ε * t) (hmirror t ht)).2.1)
      (hf _ (hmirror t ht)) (hflux _ (hmirror t ht))
  have hznonneg : ∀ t ∈ Icc 0 ((1 - a) / ε),
      0 ≤ -ε * f₁ (1 - ε * t) / f (1 - ε * t) := by
    intro t ht
    have hpt := hp (1 - ε * t) (hmirror t ht)
    apply div_nonneg _ hpt.2.1.le
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hε.le) hpt.2.2.le
  have herr := inverted_riccati_squared_error hε hεsmall hscale hz
    (by simpa using hinit) hznonneg
  intro y hy
  have hy1 : y ≤ 1 := by linarith [hy.2]
  have ht : (1 - y) / ε ∈ Icc 0 ((1 - a) / ε) := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hy1) hε.le
    · exact div_le_div_of_nonneg_right (by linarith [hy.1]) hε.le
  have hlayer : 1 / (2 * ε) ≤ (1 - y) / ε := by
    apply (div_le_div_iff₀ (show 0 < 2 * ε by positivity) hε).mpr
    nlinarith [hy.2]
  have heq : 1 - ε * ((1 - y) / ε) = y := by field_simp; ring
  simpa only [heq] using herr ((1 - y) / ε) ht hlayer

/-- Inversion of a solution in the original time variable, including the
rescaling `x = ετ`. -/
noncomputable def invertedScalar (ε : ℝ) (V : ℝ → ℝ) (y : ℝ) : ℝ :=
  V (y⁻¹ / ε) / y

/-- The exact derivative of `invertedScalar`, away from `y = 0`. -/
noncomputable def invertedScalarDeriv (ε : ℝ) (V V₁ : ℝ → ℝ) (y : ℝ) : ℝ :=
  -V (y⁻¹ / ε) / y ^ 2 - V₁ (y⁻¹ / ε) / (ε * y ^ 3)

/-- Both differential equations for the rescaled inversion, derived
algebraically from equation (30). -/
theorem invertedScalar_equations
    {ε y : ℝ} {V V₁ : ℝ → ℝ}
    (hε : ε ≠ 0) (hy : y ≠ 0)
    (hV : HasDerivAt V (V₁ (y⁻¹ / ε)) (y⁻¹ / ε))
    (hflux : HasDerivAt (fun t => (1 + (ε ^ 2 * t ^ 2) ^ 2) * V₁ t)
      (2 * (1 - ε ^ 2 * (ε ^ 2 * (y⁻¹ / ε) ^ 2)) * V (y⁻¹ / ε)) (y⁻¹ / ε)) :
    HasDerivAt (invertedScalar ε V) (invertedScalarDeriv ε V V₁ y) y ∧
    HasDerivAt (fun z => (1 + z ^ 4) * invertedScalarDeriv ε V V₁ z)
      ((2 / ε ^ 2 - 2 * y ^ 2) * invertedScalar ε V y) y := by
  have harg := (hasDerivAt_inv hy).div_const ε
  have h0 := hV.comp y harg
  have h1 := (equation30_second_derivative hflux).comp y harg
  have h2 := (hasDerivAt_id y).fun_pow 2
  have h3 := ((hasDerivAt_id y).fun_pow 3).const_mul ε
  have h4 := ((hasDerivAt_id y).fun_pow 4).const_add 1
  have hDne : 1 + (ε ^ 2 * (y⁻¹ / ε) ^ 2) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  constructor
  · apply (h0.div (hasDerivAt_id y) hy).congr_deriv
    dsimp [invertedScalarDeriv]
    field_simp
    ring
  · apply (h4.mul ((h0.neg.div h2 (pow_ne_zero 2 hy)).sub
      (h1.div h3 (mul_ne_zero hε (pow_ne_zero 3 hy))))).congr_deriv
    dsimp [invertedScalar]
    field_simp
    ring

/-- At the start of inversion the Riccati variable has an absolute bound,
independent of the original initial nonnegative slope. -/
theorem invertedScalar_initial_bound
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t ∈ Icc 0 (1 / ε), HasDerivAt V (V₁ t) t)
    (hflux : ∀ t ∈ Icc 0 (1 / ε),
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    0 < invertedScalar ε V 1 ∧ invertedScalarDeriv ε V V₁ 1 < 0 ∧
      -ε * invertedScalarDeriv ε V V₁ 1 / invertedScalar ε V 1 ≤ 4 := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hT : 0 ≤ 1 / ε := by positivity
  have hscale : ε ^ 2 * (1 / ε) ^ 2 ≤ 1 := by field_simp; norm_num
  have hβsmall : ε ^ 2 ≤ 1 / 2 := by nlinarith
  have hp := equation30_positive (sq_nonneg ε) hβsmall hT hscale hV hflux hV0 hV₁0
    (1 / ε) ⟨hT, le_rfl⟩
  have hl := equation30_log_derivative_upper (sq_nonneg ε) hβsmall hT hscale
    hV hflux hV0 hV₁0 (1 / ε) ⟨by positivity, le_rfl⟩
  have hVne : V (1 / ε) ≠ 0 := ne_of_gt hp.1
  dsimp [invertedScalar, invertedScalarDeriv]
  simp only [inv_one, one_pow, div_one, mul_one, neg_mul]
  refine ⟨hp.1, ?_, ?_⟩
  · have hquot : 0 ≤ V₁ (1 / ε) / ε := div_nonneg hp.2 hε.le
    linarith
  · have heq : -(ε * (-(V (1 / ε)) - V₁ (1 / ε) / ε)) / V (1 / ε) =
        ε + V₁ (1 / ε) / V (1 / ε) := by field_simp; ring
    rw [heq]
    rw [one_div_one_div] at hl
    linarith

/-- The full uniform estimate (31) for the scalar equation, including the
rescaling, inversion, positivity, and removal of all dependence on the
original nonnegative initial slope. -/
theorem equation30_inverted_riccati_error
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ y, 0 < y → y ≤ 1 / 2 →
      |(-ε * invertedScalarDeriv ε V V₁ y / invertedScalar ε V y) ^ 2 -
        2 / (1 + y ^ 4)| ≤ 360 * ε := by
  have hinit := invertedScalar_initial_bound hε hεsmall
    (fun t ht => hV t ht.1) (fun t ht => hflux t ht.1) hV0 hV₁0
  intro y hy hyhalf
  have heqs : ∀ s ∈ Icc y 1,
      HasDerivAt (invertedScalar ε V) (invertedScalarDeriv ε V V₁ s) s ∧
      HasDerivAt (fun z => (1 + z ^ 4) * invertedScalarDeriv ε V V₁ z)
        ((2 / ε ^ 2 - 2 * s ^ 2) * invertedScalar ε V s) s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hy hs.1
    have harg : 0 ≤ s⁻¹ / ε := by positivity
    exact invertedScalar_equations (ne_of_gt hε) (ne_of_gt hspos)
      (hV _ harg) (hflux _ harg)
  exact inversion_riccati_error hε hεsmall hy.le
    (fun s hs => (heqs s hs).1) (fun s hs => (heqs s hs).2)
    hinit.1 hinit.2.1 hinit.2.2 y ⟨le_rfl, hyhalf⟩

/-- The Wronskian flux of two solutions of `(D u')' = c u` is conserved. -/
theorem flux_wronskian_constant
    {D c u u₁ v v₁ : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * u₁ s) (c t * u t) t)
    (hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * v₁ s) (c t * v t) t) :
    ∀ t ∈ Icc a b,
      u t * (D t * v₁ t) - (D t * u₁ t) * v t =
        u a * (D a * v₁ a) - (D a * u₁ a) * v a := by
  have hw : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => u s * (D s * v₁ s) - (D s * u₁ s) * v s) 0 t := by
    intro t ht
    apply (((hu t ht).mul (hfv t ht)).sub ((hfu t ht).mul (hv t ht))).congr_deriv
    ring
  exact constant_of_has_deriv_right_zero
    (fun t ht => (hw t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hw t (Ico_subset_Icc_self ht)).hasDerivWithinAt)

/-- The derivative of the quotient of two scalar solutions, expressed using
their initial Wronskian rather than either exponentially large solution. -/
theorem quotient_derivative_of_flux
    {D c u u₁ v v₁ : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * u₁ s) (c t * u t) t)
    (hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * v₁ s) (c t * v t) t)
    (hD : ∀ t ∈ Icc a b, D t ≠ 0) (hupos : ∀ t ∈ Icc a b, u t ≠ 0) :
    ∀ t ∈ Icc a b,
      HasDerivAt (fun s => v s / u s)
        ((u a * (D a * v₁ a) - (D a * u₁ a) * v a) / (D t * (u t) ^ 2)) t := by
  intro t ht
  apply ((hv t ht).div (hu t ht) (hupos t ht)).congr_deriv
  have hw := flux_wronskian_constant hu hv hfu hfv t ht
  calc
    (v₁ t * u t - v t * u₁ t) / (u t) ^ 2 =
        (u t * (D t * v₁ t) - (D t * u₁ t) * v t) / (D t * (u t) ^ 2) := by
      field_simp [hD t ht, hupos t ht]
    _ = _ := by rw [hw]

/-- The exact reduction-of-order formula on a closed interval.  Its integral
contains the reciprocal square of the positive reference solution. -/
theorem reduction_of_order
    {D c u u₁ v v₁ : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * u₁ s) (c t * u t) t)
    (hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * v₁ s) (c t * v t) t)
    (hDc : ContinuousOn D (Icc a b))
    (hD : ∀ t ∈ Icc a b, D t ≠ 0) (hupos : ∀ t ∈ Icc a b, u t ≠ 0) :
    ∀ t ∈ Icc a b,
      v t = u t * (v a / u a +
        (u a * (D a * v₁ a) - (D a * u₁ a) * v a) *
          ∫ s in a..t, 1 / (D s * (u s) ^ 2)) := by
  intro t ht
  have hsubset : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have huc : ContinuousOn u (Icc a b) :=
    fun s hs => (hu s hs).continuousAt.continuousWithinAt
  have hic : ContinuousOn (fun s => 1 / (D s * (u s) ^ 2)) (Icc a b) :=
    continuousOn_const.div (hDc.mul (huc.pow 2))
      (fun s hs => mul_ne_zero (hD s hs) (pow_ne_zero 2 (hupos s hs)))
  have hii : IntervalIntegrable (fun s => 1 / (D s * (u s) ^ 2))
      MeasureTheory.volume a t := (hic.mono hsubset).intervalIntegrable
  have hdi := hii.const_mul (u a * (D a * v₁ a) - (D a * u₁ a) * v a)
  have hd := quotient_derivative_of_flux hu hv hfu hfv hD hupos
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => (hd s (hsubset hs)).congr_deriv
      (by simp only [div_eq_mul_inv]; ring)) hdi
  rw [intervalIntegral.integral_const_mul] at hint
  have hune : u t ≠ 0 := hupos t ht
  have hratio : v t / u t = v a / u a +
      (u a * (D a * v₁ a) - (D a * u₁ a) * v a) *
        ∫ s in a..t, 1 / (D s * (u s) ^ 2) := by linarith
  rw [← hratio]
  field_simp

/-- Positivity and decrease of the inverted scalar solution for every
positive inversion coordinate. -/
theorem invertedScalar_positive
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ y, 0 < y → y ≤ 1 →
      invertedScalar ε V 1 ≤ invertedScalar ε V y ∧
      0 < invertedScalar ε V y ∧ invertedScalarDeriv ε V V₁ y < 0 := by
  have hinit := invertedScalar_initial_bound hε hεsmall
    (fun t ht => hV t ht.1) (fun t ht => hflux t ht.1) hV0 hV₁0
  intro y hy hy1
  have heqs : ∀ s ∈ Icc y 1,
      HasDerivAt (invertedScalar ε V) (invertedScalarDeriv ε V V₁ s) s ∧
      HasDerivAt (fun z => (1 + z ^ 4) * invertedScalarDeriv ε V V₁ z)
        ((2 / ε ^ 2 - 2 * s ^ 2) * invertedScalar ε V s) s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hy hs.1
    have harg : 0 ≤ s⁻¹ / ε := by positivity
    exact invertedScalar_equations (ne_of_gt hε) (ne_of_gt hspos)
      (hV _ harg) (hflux _ harg)
  exact inversion_positive (sq_pos_of_pos hε) (by nlinarith : ε ^ 2 ≤ 1) hy.le
    (fun s hs => (heqs s hs).1) (fun s hs => (heqs s hs).2)
    hinit.1 hinit.2.1 y ⟨le_rfl, hy1⟩

/-- Growth remains at least the value at `x=1` divided by `x` after
inversion.  This is the lower bound used in the exponential gain estimate. -/
theorem equation30_post_inversion_lower
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ x, 1 ≤ x → V (1 / ε) / x ≤ V (x / ε) ∧ 0 < V (x / ε) := by
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hypos : 0 < 1 / x := by positivity
  have hy1 : 1 / x ≤ 1 := (div_le_one hxpos).mpr hx
  have hp := invertedScalar_positive hε hεsmall hV hflux hV0 hV₁0 (1 / x) hypos hy1
  have hid : invertedScalar ε V (1 / x) = x * V (x / ε) := by
    simp [invertedScalar, one_div, div_inv_eq_mul, mul_comm]
  have hid1 : invertedScalar ε V 1 = V (1 / ε) := by simp [invertedScalar]
  rw [hid, hid1] at hp
  constructor
  · apply (div_le_iff₀ hxpos).mpr
    nlinarith [hp.1]
  · exact pos_of_mul_pos_right hp.2.1 hxpos.le

/-- A solution with the source's initial conditions stays positive for every
nonnegative original time, including beyond the inversion point. -/
theorem equation30_global_positive
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ t, 0 ≤ t → 0 < V t := by
  intro t ht
  have hεne : ε ≠ 0 := ne_of_gt hε
  by_cases hpre : t ≤ 1 / ε
  · have hT : 0 ≤ 1 / ε := by positivity
    have hscale : ε ^ 2 * (1 / ε) ^ 2 ≤ 1 := by field_simp; norm_num
    exact (equation30_positive (sq_nonneg ε) (by nlinarith) hT hscale
      (fun s hs => hV s hs.1) (fun s hs => hflux s hs.1) hV0 hV₁0 t ⟨ht, hpre⟩).1
  · have hx : 1 ≤ ε * t := by
      have := (div_le_iff₀ hε).mp (le_of_not_ge hpre)
      nlinarith
    have hp := (equation30_post_inversion_lower hε hεsmall hV hflux hV0 hV₁0 (ε * t) hx).2
    simpa only [mul_div_cancel_left₀ t hεne] using hp

/-- Reduction of order in the source's normalization `V₀(0)=1`,
`V₀'(0)=0`, `Vλ(0)=1`, `Vλ'(0)=λ`. -/
theorem equation30_reduction_of_order
    {ε lam : ℝ} {U U₁ V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hfluxV : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) (hV0 : V 0 = 1) (hV₁0 : V₁ 0 = lam) :
    ∀ t, 0 ≤ t → V t = U t *
      (1 + lam * ∫ s in (0 : ℝ)..t, 1 / ((1 + (ε ^ 2 * s ^ 2) ^ 2) * (U s) ^ 2)) := by
  have hup := equation30_global_positive hε hεsmall hU hfluxU hU0 (by rw [hU₁0])
  intro t ht
  have hr := reduction_of_order
    (a := 0) (b := t)
    (D := fun s => 1 + (ε ^ 2 * s ^ 2) ^ 2)
    (c := fun s => 2 * (1 - ε ^ 2 * (ε ^ 2 * s ^ 2)))
    (fun s hs => hU s hs.1) (fun s hs => hV s hs.1)
    (fun s hs => hfluxU s hs.1) (fun s hs => hfluxV s hs.1)
    (by fun_prop) (fun _ _ => ne_of_gt (by positivity))
    (fun s hs => ne_of_gt (hup s hs.1)) t ⟨ht, le_rfl⟩
  simpa [hU0, hU₁0, hV0, hV₁0] using hr

/-- A fixed upper bound for the zero-slope reference solution on `[0,1]`. -/
theorem equation30_zero_slope_prefix_upper
    {ε : ℝ} {U U₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hU : ∀ t ∈ Icc 0 1, HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t ∈ Icc 0 1,
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) :
    ∀ t ∈ Icc 0 1, U t ≤ exp 3 := by
  have hp := equation30_positive (sq_nonneg ε) (by nlinarith) (by norm_num : (0 : ℝ) ≤ 1)
    (by simp only [one_pow, mul_one]; nlinarith : ε ^ 2 * (1 : ℝ) ^ 2 ≤ 1)
    hU hfluxU hU0 (by rw [hU₁0])
  have hsum : ∀ t ∈ Icc 0 1,
      U t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * U₁ t ≤ exp (3 * t) := by
    apply image_le_of_deriv_right_lt_deriv_boundary
      (f := fun t => U t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * U₁ t)
      (f' := fun t => U₁ t + 2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t)
      (B := fun t => exp (3 * t)) (B' := fun t => 3 * exp (3 * t))
      (fun t ht => ((hU t ht).add (hfluxU t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hU t (Ico_subset_Icc_self ht)).add
        (hfluxU t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (by simp [hU0, hU₁0])
      (fun t => by
        apply (((hasDerivAt_id t).const_mul 3).exp).congr_deriv
        dsimp
        ring)
    intro t ht hboundary
    have hti := Ico_subset_Icc_self ht
    have hpt := hp t hti
    have hD : 1 ≤ 1 + (ε ^ 2 * t ^ 2) ^ 2 := by nlinarith [sq_nonneg (ε ^ 2 * t ^ 2)]
    have hfirst := mul_le_mul_of_nonneg_right hD hpt.2
    have hc : 2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) ≤ 2 := by
      nlinarith [mul_nonneg (sq_nonneg ε) (mul_nonneg (sq_nonneg ε) (sq_nonneg t))]
    have hsecond := mul_le_mul_of_nonneg_right hc hpt.1.le
    have hFn : 0 ≤ (1 + (ε ^ 2 * t ^ 2) ^ 2) * U₁ t := mul_nonneg (by positivity) hpt.2
    nlinarith [exp_pos (3 * t)]
  intro t ht
  have hpt := hp t ht
  have hFn : 0 ≤ (1 + (ε ^ 2 * t ^ 2) ^ 2) * U₁ t := mul_nonneg (by positivity) hpt.2
  have he : exp (3 * t) ≤ exp 3 := exp_le_exp.mpr (by linarith [ht.2])
  linarith [hsum t ht]

/-- The reduction-of-order integral at time `1` has a positive absolute
lower bound.  No numerical approximations occur in the constant. -/
theorem equation30_reduction_integral_one_lower
    {ε : ℝ} {U U₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hU : ∀ t ∈ Icc 0 1, HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t ∈ Icc 0 1,
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) :
    1 / (2 * exp 6) ≤
      ∫ s in (0 : ℝ)..1, 1 / ((1 + (ε ^ 2 * s ^ 2) ^ 2) * (U s) ^ 2) := by
  have hp := equation30_positive (sq_nonneg ε) (by nlinarith) (by norm_num : (0 : ℝ) ≤ 1)
    (by simp only [one_pow, mul_one]; nlinarith : ε ^ 2 * (1 : ℝ) ^ 2 ≤ 1)
    hU hfluxU hU0 (by rw [hU₁0])
  have hu := equation30_zero_slope_prefix_upper hε hεsmall hU hfluxU hU0 hU₁0
  have huc : ContinuousOn U (Icc 0 1) := fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have hic : ContinuousOn (fun s => 1 / ((1 + (ε ^ 2 * s ^ 2) ^ 2) * (U s) ^ 2))
      (Icc 0 1) := by
    apply continuousOn_const.div
    · exact (by fun_prop : ContinuousOn (fun s : ℝ => 1 + (ε ^ 2 * s ^ 2) ^ 2) (Icc 0 1)).mul
        (huc.pow 2)
    · intro t ht
      exact ne_of_gt (mul_pos (by positivity) (sq_pos_of_pos (hp t ht).1))
  have hint : IntervalIntegrable (fun s => 1 / ((1 + (ε ^ 2 * s ^ 2) ^ 2) * (U s) ^ 2))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hic
  have hbound : ∀ t ∈ Icc 0 1,
      1 / (2 * exp 6) ≤ 1 / ((1 + (ε ^ 2 * t ^ 2) ^ 2) * (U t) ^ 2) := by
    intro t ht
    have hpt := hp t ht
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have heps : ε ^ 2 ≤ 1 := by nlinarith
    have hinside : 0 ≤ ε ^ 2 * t ^ 2 ∧ ε ^ 2 * t ^ 2 ≤ 1 := by
      constructor
      · positivity
      · nlinarith [mul_nonneg (sub_nonneg.mpr heps) (sq_nonneg t)]
    have hD : 1 + (ε ^ 2 * t ^ 2) ^ 2 ≤ 2 := by nlinarith [hinside.1, hinside.2]
    have hUsq : (U t) ^ 2 ≤ (exp 3) ^ 2 := (sq_le_sq₀ hpt.1.le (exp_pos 3).le).mpr (hu t ht)
    have hprod := mul_le_mul hD hUsq (sq_nonneg (U t)) (by norm_num : (0 : ℝ) ≤ 2)
    have he : (exp (3 : ℝ)) ^ 2 = exp 6 := by
      rw [pow_two, ← exp_add]
      norm_num
    rw [he] at hprod
    exact one_div_le_one_div_of_le
      (mul_pos (by positivity) (sq_pos_of_pos hpt.1)) hprod
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 1 / (2 * exp 6))
      MeasureTheory.volume 0 1) hint hbound
  simpa using hi

/-- The same absolute lower bound holds for the reduction integral at every
later time, because its integrand is nonnegative. -/
theorem equation30_reduction_integral_lower
    {ε : ℝ} {U U₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) :
    ∀ t, 1 ≤ t → 1 / (2 * exp 6) ≤
      ∫ s in (0 : ℝ)..t, 1 / ((1 + (ε ^ 2 * s ^ 2) ^ 2) * (U s) ^ 2) := by
  have hpos := equation30_global_positive hε hεsmall hU hfluxU hU0 (by rw [hU₁0])
  have hI1 := equation30_reduction_integral_one_lower hε hεsmall
    (fun s hs => hU s hs.1) (fun s hs => hfluxU s hs.1) hU0 hU₁0
  intro t ht
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  have huc : ContinuousOn U (Icc 0 t) := fun s hs => (hU s hs.1).continuousAt.continuousWithinAt
  have hic : ContinuousOn (fun s => 1 / ((1 + (ε ^ 2 * s ^ 2) ^ 2) * (U s) ^ 2))
      (Icc 0 t) := by
    apply continuousOn_const.div
    · exact (by fun_prop : ContinuousOn (fun s : ℝ => 1 + (ε ^ 2 * s ^ 2) ^ 2) (Icc 0 t)).mul
        (huc.pow 2)
    · intro s hs
      exact ne_of_gt (mul_pos (by positivity) (sq_pos_of_pos (hpos s hs.1)))
  have hint : IntervalIntegrable (fun s => 1 / ((1 + (ε ^ 2 * s ^ 2) ^ 2) * (U s) ^ 2))
      MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le ht0] using hic
  have hmono := intervalIntegral.integral_mono_interval (a := (0 : ℝ)) (b := 1)
    (c := (0 : ℝ)) (d := t) le_rfl zero_le_one ht
    (Filter.Eventually.of_forall (fun s : ℝ => by positivity)) hint
  exact hI1.trans hmono

/-- The solution with slope `lam ≥ 0` dominates the zero-slope reference
solution by a fixed multiple of `(1+lam)` after time `1`. -/
theorem equation30_slope_uniform_lower
    {ε lam : ℝ} {U U₁ V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hlam : 0 ≤ lam)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hfluxV : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) (hV0 : V 0 = 1) (hV₁0 : V₁ 0 = lam) :
    ∀ t, 1 ≤ t → ((1 + lam) / (2 * exp 6)) * U t ≤ V t := by
  have hpos := equation30_global_positive hε hεsmall hU hfluxU hU0 (by rw [hU₁0])
  intro t ht
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  rw [equation30_reduction_of_order hε hεsmall hU hV hfluxU hfluxV hU0 hU₁0 hV0 hV₁0 t ht0]
  have hI := equation30_reduction_integral_lower hε hεsmall hU hfluxU hU0 hU₁0 t ht
  have hc : 1 / (2 * exp 6) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * exp 6)).mpr
    linarith [add_one_le_exp (6 : ℝ)]
  have hi : (1 + lam) / (2 * exp 6) ≤
      1 + lam * ∫ s in (0 : ℝ)..t, 1 / ((1 + (ε ^ 2 * s ^ 2) ^ 2) * (U s) ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hI hlam
    simp only [div_eq_mul_inv] at hc hm ⊢
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hi (hpos t ht0).le]

/-- Before `x=1`, the original scalar solution is nondecreasing. -/
theorem equation30_prefix_monotone
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    MonotoneOn V (Icc 0 (1 / ε)) := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hscale : ε ^ 2 * (1 / ε) ^ 2 ≤ 1 := by field_simp; norm_num
  have hp := equation30_positive (sq_nonneg ε) (by nlinarith)
    (by positivity : 0 ≤ 1 / ε) hscale
    (fun t ht => hV t ht.1) (fun t ht => hflux t ht.1) hV0 hV₁0
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (1 / ε))
    (fun t ht => (hV t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hV t (interior_subset ht).1).hasDerivWithinAt)
  intro t ht
  exact (hp t (interior_subset ht)).2

/-- In inversion coordinates the scalar solution is nonincreasing. -/
theorem invertedScalar_antitone
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    AntitoneOn (invertedScalar ε V) (Ioc 0 1) := by
  have hd : ∀ y ∈ Ioc 0 1,
      HasDerivAt (invertedScalar ε V) (invertedScalarDeriv ε V V₁ y) y := by
    intro y hy
    have harg : 0 ≤ y⁻¹ / ε := div_nonneg (inv_nonneg.mpr hy.1.le) hε.le
    exact (invertedScalar_equations (ne_of_gt hε) (ne_of_gt hy.1)
      (hV _ harg) (hflux _ harg)).1
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (0 : ℝ) 1)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
  intro y hy
  have hyy := interior_subset hy
  exact (invertedScalar_positive hε hεsmall hV hflux hV0 hV₁0 y hyy.1 hyy.2).2.2.le

/-- After `x=1`, the product `t V(t)` is nondecreasing. -/
theorem equation30_weighted_monotone
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    MonotoneOn (fun t => t * V t) (Ici (1 / ε)) := by
  have hanti := invertedScalar_antitone hε hεsmall hV hflux hV0 hV₁0
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hcalc : ∀ r : ℝ, invertedScalar ε V (1 / (ε * r)) = ε * (r * V r) := by
    intro r
    have harg : (1 / (ε * r))⁻¹ / ε = r := by rw [one_div, inv_inv]; field_simp
    rw [invertedScalar, harg, one_div, div_inv_eq_mul]
    ring
  intro s hs t ht hst
  have hthreshold : 0 < 1 / ε := by positivity
  have hspos : 0 < s := hthreshold.trans_le hs
  have htpos : 0 < t := hthreshold.trans_le ht
  have hεs : 1 ≤ ε * s := by have := (div_le_iff₀ hε).mp hs; nlinarith
  have hεt : 1 ≤ ε * t := by have := (div_le_iff₀ hε).mp ht; nlinarith
  have hys : 1 / (ε * s) ∈ Ioc 0 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr hεs⟩
  have hyt : 1 / (ε * t) ∈ Ioc 0 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr hεt⟩
  have hyorder : 1 / (ε * t) ≤ 1 / (ε * s) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hst hε.le)
  have hm := hanti hyt hys hyorder
  rw [hcalc s, hcalc t] at hm
  exact (mul_le_mul_iff_right₀ hε).mp hm

/-- The reference solution can decrease only by a polynomial factor on a
bounded time interval.  This is the ratio estimate used in the relative
propagator argument. -/
theorem equation30_relative_ratio
    {ε Θ : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ Θ → V s ≤ Θ * V t := by
  have hpos := equation30_global_positive hε hεsmall hV hflux hV0 hV₁0
  have hpre := equation30_prefix_monotone hε hεsmall hV hflux hV0 hV₁0
  have hpost := equation30_weighted_monotone hε hεsmall hV hflux hV0 hV₁0
  have hthreshold : 1 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hthreshold0 : 0 ≤ 1 / ε := by positivity
  intro s t hs hst ht
  have ht0 : 0 ≤ t := hs.trans hst
  have htpos := hpos t ht0
  by_cases htp : t ≤ 1 / ε
  · have hm := hpre ⟨hs, hst.trans htp⟩ ⟨ht0, htp⟩ hst
    nlinarith
  · have htpost : 1 / ε ≤ t := le_of_not_ge htp
    by_cases hsp : s ≤ 1 / ε
    · have hbefore := hpre ⟨hs, hsp⟩ ⟨hthreshold0, le_rfl⟩ hsp
      have hafter := hpost (show 1 / ε ∈ Ici (1 / ε) by simp) htpost htpost
      have hmidpos := hpos (1 / ε) hthreshold0
      nlinarith
    · have hspost : 1 / ε ≤ s := le_of_not_ge hsp
      have hm := hpost hspost htpost hst
      have hspos := hpos s hs
      nlinarith

/-- The exact logarithmic-derivative equation wherever the scalar solution
does not vanish. -/
theorem equation30_hasDerivAt_logderivative
    {ε t : ℝ} {V V₁ : ℝ → ℝ}
    (hV : HasDerivAt V (V₁ t) t)
    (hflux : HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
      (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hVne : V t ≠ 0) :
    HasDerivAt (fun s => V₁ s / V s)
      (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) / (1 + (ε ^ 2 * t ^ 2) ^ 2) -
        (4 * (ε ^ 2) ^ 2 * t ^ 3 / (1 + (ε ^ 2 * t ^ 2) ^ 2)) * (V₁ t / V t) -
        (V₁ t / V t) ^ 2) t := by
  have hDne : 1 + (ε ^ 2 * t ^ 2) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  apply ((equation30_second_derivative hflux).div hV hVne).congr_deriv
  field_simp

/-- The derivative of `t V(t)` is strictly positive after inversion. -/
theorem equation30_post_inversion_positive_derivative
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ t, 1 / ε ≤ t → 0 < V t + t * V₁ t := by
  intro t ht
  have hεne : ε ≠ 0 := ne_of_gt hε
  have htpos : 0 < t := lt_of_lt_of_le (by positivity : 0 < 1 / ε) ht
  have htne : t ≠ 0 := ne_of_gt htpos
  have hεt : 1 ≤ ε * t := by have := (div_le_iff₀ hε).mp ht; nlinarith
  have hypos : 0 < 1 / (ε * t) := by positivity
  have hy1 : 1 / (ε * t) ≤ 1 := (div_le_one (by positivity)).mpr hεt
  have hp := (invertedScalar_positive hε hεsmall hV hflux hV0 hV₁0
    (1 / (ε * t)) hypos hy1).2.2
  have harg : (1 / (ε * t))⁻¹ / ε = t := by rw [one_div, inv_inv]; field_simp
  have heq : invertedScalarDeriv ε V V₁ (1 / (ε * t)) =
      -((ε * t) ^ 2 * (V t + t * V₁ t)) := by
    rw [invertedScalarDeriv, harg]
    field_simp
    ring
  rw [heq] at hp
  have hprod : 0 < (ε * t) ^ 2 * (V t + t * V₁ t) := by linarith
  exact pos_of_mul_pos_right hprod (sq_nonneg _)

/-- A uniform absolute logarithmic-derivative bound for the zero-slope
reference solution, valid on the whole forward interval. -/
theorem equation30_zero_slope_logderivative_bound
    {ε : ℝ} {U U₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) :
    ∀ t, 0 ≤ t → |U₁ t / U t| ≤ 2 := by
  have hpos := equation30_global_positive hε hεsmall hU hfluxU hU0 (by rw [hU₁0])
  have hupper : ∀ t, 0 ≤ t → U₁ t / U t ≤ 2 := by
    intro T hT
    have hd : ∀ t ∈ Icc 0 T,
        HasDerivAt (fun s => U₁ s / U s)
          (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) / (1 + (ε ^ 2 * t ^ 2) ^ 2) -
            (4 * (ε ^ 2) ^ 2 * t ^ 3 / (1 + (ε ^ 2 * t ^ 2) ^ 2)) * (U₁ t / U t) -
            (U₁ t / U t) ^ 2) t :=
      fun t ht => equation30_hasDerivAt_logderivative (hU t ht.1) (hfluxU t ht.1)
        (ne_of_gt (hpos t ht.1))
    have hfence := image_le_of_deriv_right_lt_deriv_boundary
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (B := fun _ => 2) (B' := fun _ => 0)
      (by simp [hU0, hU₁0]) (fun t => hasDerivAt_const t 2)
      (fun t ht hboundary => by
        have ht0 := ht.1
        have hDpos : 0 < 1 + (ε ^ 2 * t ^ 2) ^ 2 := by positivity
        have hDge : 1 ≤ 1 + (ε ^ 2 * t ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (ε ^ 2 * t ^ 2)]
        have hquo : 2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) /
            (1 + (ε ^ 2 * t ^ 2) ^ 2) ≤ 2 := by
          apply (div_le_iff₀ hDpos).mpr
          nlinarith [mul_nonneg (sq_nonneg ε) (mul_nonneg (sq_nonneg ε) (sq_nonneg t))]
        have hcoef : 0 ≤ 4 * (ε ^ 2) ^ 2 * t ^ 3 / (1 + (ε ^ 2 * t ^ 2) ^ 2) := by positivity
        rw [hboundary]
        nlinarith)
    exact hfence ⟨hT, le_rfl⟩
  intro t ht
  apply abs_le.mpr
  refine ⟨?_, hupper t ht⟩
  by_cases hpre : t ≤ 1 / ε
  · have hεne : ε ≠ 0 := ne_of_gt hε
    have hscale : ε ^ 2 * (1 / ε) ^ 2 ≤ 1 := by field_simp; norm_num
    have hp := (equation30_positive (sq_nonneg ε) (by nlinarith)
      (by positivity : 0 ≤ 1 / ε) hscale
      (fun s hs => hU s hs.1) (fun s hs => hfluxU s hs.1) hU0 (by rw [hU₁0]) t ⟨ht, hpre⟩).2
    have hq := div_nonneg hp (hpos t ht).le
    linarith
  · have htpost : 1 / ε ≤ t := le_of_not_ge hpre
    have ht1 : 1 ≤ t := by
      have hbase : 1 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
      exact hbase.trans htpost
    have hcomb := equation30_post_inversion_positive_derivative hε hεsmall hU hfluxU hU0
      (by rw [hU₁0]) t htpost
    have hprod : 0 < t * (U₁ t + U t) := by nlinarith [hpos t ht]
    have hsum := pos_of_mul_pos_right hprod ht
    apply (le_div_iff₀ (hpos t ht)).mpr
    linarith [hpos t ht]

/-- Reduction of order normalized by the reference value at the initial
time.  This is the form used for relative, rather than absolute, stability. -/
theorem reduction_of_order_relative
    {D c u u₁ v v₁ : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * u₁ s) (c t * u t) t)
    (hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * v₁ s) (c t * v t) t)
    (hDc : ContinuousOn D (Icc a b))
    (hD : ∀ t ∈ Icc a b, D t ≠ 0) (hupos : ∀ t ∈ Icc a b, u t ≠ 0) :
    ∀ t ∈ Icc a b,
      v t = (u t / u a) * (v a + D a * (v₁ a - (u₁ a / u a) * v a) *
        ∫ s in a..t, (u a / u s) ^ 2 / D s) := by
  intro t ht
  have hane : u a ≠ 0 := hupos a ⟨le_rfl, ht.1.trans ht.2⟩
  have hint : (∫ s in a..t, (u a / u s) ^ 2 / D s) =
      (u a) ^ 2 * ∫ s in a..t, 1 / (D s * (u s) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext s
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hint, reduction_of_order hu hv hfu hfv hDc hD hupos t ht]
  field_simp

/-- The derivative counterpart of normalized reduction of order. -/
theorem reduction_of_order_derivative_relative
    {D c u u₁ v v₁ : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * u₁ s) (c t * u t) t)
    (hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * v₁ s) (c t * v t) t)
    (hD : ∀ t ∈ Icc a b, D t ≠ 0) (hupos : ∀ t ∈ Icc a b, u t ≠ 0) :
    ∀ t ∈ Icc a b,
      v₁ t = (u₁ t / u t) * v t +
        (u a / u t) * D a * (v₁ a - (u₁ a / u a) * v a) / D t := by
  intro t ht
  have hane : u a ≠ 0 := hupos a ⟨le_rfl, ht.1.trans ht.2⟩
  have hw := flux_wronskian_constant hu hv hfu hfv t ht
  field_simp [hupos t ht, hD t ht]
  nlinarith [hw]

/-- A polynomial bound for the normalized reduction integral. -/
theorem relative_reduction_integral_bound
    {D u : ℝ → ℝ} {a b Θ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ)
    (hDc : ContinuousOn D (Icc a b)) (huc : ContinuousOn u (Icc a b))
    (hD : ∀ s ∈ Icc a b, 1 ≤ D s)
    (hu : ∀ s ∈ Icc a b, 0 < u s)
    (hratio : ∀ s ∈ Icc a b, u a ≤ Θ * u s) :
    0 ≤ (∫ s in a..b, (u a / u s) ^ 2 / D s) ∧
      (∫ s in a..b, (u a / u s) ^ 2 / D s) ≤ Θ ^ 3 := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hcont : ContinuousOn (fun s => (u a / u s) ^ 2 / D s) (Icc a b) :=
    ((continuousOn_const.div huc (fun s hs => ne_of_gt (hu s hs))).pow 2).div hDc
      (fun s hs => ne_of_gt (lt_of_lt_of_le zero_lt_one (hD s hs)))
  have hint : IntervalIntegrable (fun s => (u a / u s) ^ 2 / D s) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using hcont
  have hbound : ∀ s ∈ Icc a b, (u a / u s) ^ 2 / D s ≤ Θ ^ 2 := by
    intro s hs
    have hq0 : 0 ≤ u a / u s := div_nonneg (hu a haI).le (hu s hs).le
    have hq : u a / u s ≤ Θ := (div_le_iff₀ (hu s hs)).mpr (hratio s hs)
    have hΘ0 : 0 ≤ Θ := hq0.trans hq
    have hq2 : (u a / u s) ^ 2 ≤ Θ ^ 2 := (sq_le_sq₀ hq0 hΘ0).mpr hq
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hD s hs))).mpr
    have hm := mul_le_mul_of_nonneg_left (hD s hs) (sq_nonneg Θ)
    nlinarith
  constructor
  · apply intervalIntegral.integral_nonneg hab
    intro s hs
    exact div_nonneg (sq_nonneg _) (le_trans zero_le_one (hD s hs))
  · have hi := intervalIntegral.integral_mono_on hab hint
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => Θ ^ 2) MeasureTheory.volume a b) hbound
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
    have hm := mul_le_mul_of_nonneg_right (show b - a ≤ Θ by linarith) (sq_nonneg Θ)
    nlinarith

/-- A relative propagator estimate with an explicit polynomial loss.
The large reference amplitude enters only through `u b / u a`. -/
theorem relative_propagator_bound
    {D c u u₁ v v₁ : ℝ → ℝ} {a b Θ : ℝ}
    (hΘ : 1 ≤ Θ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * u₁ s) (c t * u t) t)
    (hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * v₁ s) (c t * v t) t)
    (hDc : ContinuousOn D (Icc a b))
    (hD : ∀ t ∈ Icc a b, 1 ≤ D t ∧ D t ≤ 2 * Θ ^ 4)
    (hupos : ∀ t ∈ Icc a b, 0 < u t)
    (hlog : ∀ t ∈ Icc a b, |u₁ t / u t| ≤ 2)
    (hratio : ∀ t ∈ Icc a b, u a ≤ Θ * u t) :
    |v b| + |v₁ b| ≤ 20 * Θ ^ 8 * (u b / u a) * (|v a| + |v₁ a|) := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have huane : u a ≠ 0 := ne_of_gt (hupos a haI)
  have hubne : u b ≠ 0 := ne_of_gt (hupos b hbI)
  have hDne : ∀ t ∈ Icc a b, D t ≠ 0 :=
    fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one (hD t ht).1)
  have huc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  let N : ℝ := |v a| + |v₁ a|
  let E : ℝ := v₁ a - (u₁ a / u a) * v a
  let R : ℝ := u b / u a
  let J : ℝ := ∫ s in a..b, (u a / u s) ^ 2 / D s
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hR : 0 < R := div_pos (hupos b hbI) (hupos a haI)
  have hJ := relative_reduction_integral_bound ha hab hb hDc huc
    (fun t ht => (hD t ht).1) hupos hratio
  change 0 ≤ J ∧ J ≤ Θ ^ 3 at hJ
  have hE : |E| ≤ 2 * N := by
    calc
      |E| ≤ |v₁ a| + |(u₁ a / u a) * v a| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (v₁ a) ((u₁ a / u a) * v a)
      _ = |v₁ a| + |u₁ a / u a| * |v a| := by rw [abs_mul]
      _ ≤ |v₁ a| + 2 * |v a| := by
        linarith [mul_le_mul_of_nonneg_right (hlog a haI) (abs_nonneg (v a))]
      _ ≤ 2 * N := by dsimp [N]; linarith [abs_nonneg (v₁ a)]
  have hΘ0 : 0 ≤ Θ := le_trans zero_le_one hΘ
  have hpow78 : Θ ^ 7 ≤ Θ ^ 8 := pow_le_pow_right₀ hΘ (by norm_num)
  have hpow68 : Θ ^ 6 ≤ Θ ^ 8 := pow_le_pow_right₀ hΘ (by norm_num)
  have hpow8 : 1 ≤ Θ ^ 8 := one_le_pow₀ hΘ
  have hDNJ : D a * |E| * J ≤ 4 * Θ ^ 8 * N := by
    have hm := mul_le_mul
      (mul_le_mul (hD a haI).2 hE (abs_nonneg _) (by positivity)) hJ.2 hJ.1 (by positivity)
    have hp := mul_le_mul_of_nonneg_right hpow78 (show 0 ≤ 4 * N by positivity)
    nlinarith
  have hval := reduction_of_order_relative hu hv hfu hfv hDc hDne
    (fun t ht => ne_of_gt (hupos t ht)) b hbI
  change v b = R * (v a + D a * E * J) at hval
  have hvbound : |v b| ≤ R * (5 * Θ ^ 8 * N) := by
    rw [hval, abs_mul, abs_of_pos hR]
    apply mul_le_mul_of_nonneg_left _ hR.le
    have htri := abs_add_le (v a) (D a * E * J)
    have hDan : 0 ≤ D a := le_trans zero_le_one (hD a haI).1
    rw [abs_mul, abs_mul, abs_of_nonneg hDan, abs_of_nonneg hJ.1] at htri
    have hn : |v a| ≤ N := by dsimp [N]; linarith [abs_nonneg (v₁ a)]
    have hp := mul_le_mul_of_nonneg_right hpow8 hN
    nlinarith
  have hq0 : 0 ≤ u a / u b := div_nonneg (hupos a haI).le (hupos b hbI).le
  have hq : u a / u b ≤ Θ := (div_le_iff₀ (hupos b hbI)).mpr (hratio b hbI)
  have hq2 : (u a / u b) ^ 2 ≤ Θ ^ 2 := (sq_le_sq₀ hq0 hΘ0).mpr hq
  have hsecond : (u a / u b) ^ 2 * D a * |E| / D b ≤ 4 * Θ ^ 8 * N := by
    have hnum : (u a / u b) ^ 2 * D a * |E| ≤ 4 * Θ ^ 8 * N := by
      have hm := mul_le_mul
        (mul_le_mul hq2 (hD a haI).2 (le_trans zero_le_one (hD a haI).1) (sq_nonneg Θ))
        hE (abs_nonneg _) (by positivity)
      have hp := mul_le_mul_of_nonneg_right hpow68 (show 0 ≤ 4 * N by positivity)
      nlinarith
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hD b hbI).1)).mpr
    have hm := mul_le_mul_of_nonneg_left (hD b hbI).1 (show 0 ≤ 4 * Θ ^ 8 * N by positivity)
    nlinarith
  have hder := reduction_of_order_derivative_relative hu hv hfu hfv hDne
    (fun t ht => ne_of_gt (hupos t ht)) b hbI
  have heq : (u a / u b) * D a * E / D b = R * ((u a / u b) ^ 2 * D a * E / D b) := by
    dsimp [R]
    field_simp
  change v₁ b = (u₁ b / u b) * v b + (u a / u b) * D a * E / D b at hder
  rw [heq] at hder
  have hv₁bound : |v₁ b| ≤ 2 * |v b| + R * (4 * Θ ^ 8 * N) := by
    rw [hder]
    calc
      |(u₁ b / u b) * v b + R * ((u a / u b) ^ 2 * D a * E / D b)|
          ≤ |(u₁ b / u b) * v b| + |R * ((u a / u b) ^ 2 * D a * E / D b)| := abs_add_le _ _
      _ = |u₁ b / u b| * |v b| + R * ((u a / u b) ^ 2 * D a * |E| / D b) := by
        simp only [abs_mul, abs_div, abs_pow, abs_of_pos hR,
          abs_of_pos (hupos a haI), abs_of_pos (hupos b hbI),
          abs_of_nonneg (le_trans zero_le_one (hD a haI).1),
          abs_of_nonneg (le_trans zero_le_one (hD b hbI).1)]
      _ ≤ 2 * |v b| + R * (4 * Θ ^ 8 * N) := by
        exact add_le_add (mul_le_mul_of_nonneg_right (hlog b hbI) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hsecond hR.le)
  change |v b| + |v₁ b| ≤ 20 * Θ ^ 8 * R * N
  have hRN : 0 ≤ Θ ^ 8 * R * N := by positivity
  nlinarith

/-- The ideal scalar propagator has only a polynomial loss relative to the
zero-slope growing solution.  This proves the reference propagator estimate
used before (32), with the explicit constant `20`. -/
theorem equation30_relative_propagator
    {ε Θ a b : ℝ} {U U₁ Y Y₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t) t) :
    |Y b| + |Y₁ b| ≤ 20 * Θ ^ 8 * (U b / U a) * (|Y a| + |Y₁ a|) := by
  have hp := equation30_global_positive hε hεsmall hU hfluxU hU0 (by rw [hU₁0])
  have hl := equation30_zero_slope_logderivative_bound hε hεsmall hU hfluxU hU0 hU₁0
  have hr := equation30_relative_ratio hε hεsmall hΘ hU hfluxU hU0 (by rw [hU₁0])
  apply relative_propagator_bound hΘ ha hab hb
    (fun t ht => hU t (ha.trans ht.1)) hY
    (fun t ht => hfluxU t (ha.trans ht.1)) hfluxY (by fun_prop)
  · intro t ht
    have ht0 : 0 ≤ t := ha.trans ht.1
    have htΘ : t ≤ Θ := ht.2.trans hb
    have heps4 : ε ^ 4 ≤ 1 := by
      simpa using pow_le_pow_left₀ hε.le (show ε ≤ 1 by linarith) 4
    have ht4 : t ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ ht0 htΘ 4
    have hΘ4 : 1 ≤ Θ ^ 4 := one_le_pow₀ hΘ
    have hm := mul_le_mul heps4 ht4 (by positivity : 0 ≤ t ^ 4) (by norm_num : (0 : ℝ) ≤ 1)
    constructor <;> nlinarith [sq_nonneg (ε ^ 2 * t ^ 2)]
  · intro t ht
    exact hp t (ha.trans ht.1)
  · intro t ht
    exact hl t (ha.trans ht.1)
  · intro t ht
    exact hr a t ha ht.1 (ht.2.trans hb)

/-- The coarse upper barrier for the exact inverted Riccati equation. -/
theorem inverted_riccati_le_four
    {ε T : ℝ} {z : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hscale : ε * T ≤ 1)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (invertedRiccati ε t (z t)) t)
    (hz0 : z 0 ≤ 4) :
    ∀ t ∈ Icc 0 T, z t ≤ 4 := by
  apply riccati_le_four hz hz0
  · intro t ht
    have ht0 := ht.1
    have hDpos : 0 < 1 + (1 - ε * t) ^ 4 := by positivity
    apply (div_le_iff₀ hDpos).mpr
    nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (1 - ε * t)),
      show 0 ≤ (1 - ε * t) ^ 4 by positivity]
  · intro t ht
    have hprod := mul_le_mul_of_nonneg_left ht.2.le hε.le
    have hprod0 := mul_nonneg hε.le ht.1
    have hy0 : 0 ≤ 1 - ε * t := by linarith
    have hy1 : 1 - ε * t ≤ 1 := by linarith
    have hy3 : (1 - ε * t) ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ hy0 hy1 3
    have hDpos : 0 < 1 + (1 - ε * t) ^ 4 := by positivity
    apply (div_le_iff₀ hDpos).mpr
    have hm := mul_le_mul_of_nonneg_left hy3 (show 0 ≤ 4 * ε by positivity)
    nlinarith [show 0 ≤ (1 - ε * t) ^ 4 by positivity]

/-- The inverted logarithmic derivative remains in `[0,4]`, derived
directly from the scalar equation and its endpoint conditions. -/
theorem inversion_riccati_range
    {ε a : ℝ} {f f₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (ha : 0 ≤ a)
    (hf : ∀ y ∈ Icc a 1, HasDerivAt f (f₁ y) y)
    (hflux : ∀ y ∈ Icc a 1, HasDerivAt (fun z => (1 + z ^ 4) * f₁ z)
      ((2 / ε ^ 2 - 2 * y ^ 2) * f y) y)
    (hf1 : 0 < f 1) (hf₁1 : f₁ 1 < 0)
    (hinit : -ε * f₁ 1 / f 1 ≤ 4) :
    ∀ y ∈ Icc a 1, 0 ≤ -ε * f₁ y / f y ∧ -ε * f₁ y / f y ≤ 4 := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hp := inversion_positive (sq_pos_of_pos hε) (by nlinarith : ε ^ 2 ≤ 1)
    ha hf hflux hf1 hf₁1
  have hmirror : ∀ t ∈ Icc 0 ((1 - a) / ε), 1 - ε * t ∈ Icc a 1 := by
    intro t ht
    have hu : ε * t ≤ 1 - a := by
      have := (le_div_iff₀ hε).mp ht.2
      nlinarith
    have hl := mul_nonneg hε.le ht.1
    constructor <;> linarith
  have hscale : ε * ((1 - a) / ε) ≤ 1 := by field_simp; linarith
  have hz : ∀ t ∈ Icc 0 ((1 - a) / ε),
      HasDerivAt (fun s => -ε * f₁ (1 - ε * s) / f (1 - ε * s))
        (invertedRiccati ε t (-ε * f₁ (1 - ε * t) / f (1 - ε * t))) t := by
    intro t ht
    exact hasDerivAt_inverted_logderivative hεne
      (ne_of_gt (hp (1 - ε * t) (hmirror t ht)).2.1)
      (hf _ (hmirror t ht)) (hflux _ (hmirror t ht))
  have hbound := inverted_riccati_le_four hε hεsmall hscale hz (by simpa using hinit)
  intro y hy
  have ht : (1 - y) / ε ∈ Icc 0 ((1 - a) / ε) :=
    ⟨div_nonneg (sub_nonneg.mpr hy.2) hε.le,
      div_le_div_of_nonneg_right (by linarith [hy.1]) hε.le⟩
  have heq : 1 - ε * ((1 - y) / ε) = y := by field_simp; ring
  constructor
  · exact div_nonneg
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hε.le) (hp y hy).2.2.le) (hp y hy).2.1.le
  · simpa only [heq] using hbound ((1 - y) / ε) ht

/-- The absolute Riccati range for the original scalar initial value problem. -/
theorem equation30_inverted_riccati_range
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ y, 0 < y → y ≤ 1 →
      0 ≤ -ε * invertedScalarDeriv ε V V₁ y / invertedScalar ε V y ∧
      -ε * invertedScalarDeriv ε V V₁ y / invertedScalar ε V y ≤ 4 := by
  have hinit := invertedScalar_initial_bound hε hεsmall
    (fun t ht => hV t ht.1) (fun t ht => hflux t ht.1) hV0 hV₁0
  intro y hy hy1
  have heqs : ∀ s ∈ Icc y 1,
      HasDerivAt (invertedScalar ε V) (invertedScalarDeriv ε V V₁ s) s ∧
      HasDerivAt (fun z => (1 + z ^ 4) * invertedScalarDeriv ε V V₁ z)
        ((2 / ε ^ 2 - 2 * s ^ 2) * invertedScalar ε V s) s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hy hs.1
    have harg : 0 ≤ s⁻¹ / ε := by positivity
    exact invertedScalar_equations (ne_of_gt hε) (ne_of_gt hspos)
      (hV _ harg) (hflux _ harg)
  exact inversion_riccati_range hε hεsmall hy.le
    (fun s hs => (heqs s hs).1) (fun s hs => (heqs s hs).2)
    hinit.1 hinit.2.1 hinit.2.2 y ⟨le_rfl, hy1⟩

/-- The ideal next-frame numerator in inversion coordinates. -/
def idealFrameNumerator (ε y z : ℝ) : ℝ :=
  -1 + (1 + y ^ 4) * z ^ 2 + ε ^ 2 * y ^ 2 - 2 * ε * z * y ^ 3

/-- The ideal next-frame denominator divided by `x²`, where `y=1/x`. -/
def idealFrameDenominator (ε y z : ℝ) : ℝ :=
  1 - ε ^ 2 * y ^ 2 + 2 * ε * z * y ^ 3

/-- The two exact algebraic identities used for the ideal frame renewal. -/
theorem ideal_frame_identities {ε y z : ℝ} (hy : y ≠ 0) :
    (y⁻¹) ^ 2 + ε ^ 2 + (-2 * ε * y⁻¹) * (ε * y - z * y ^ 2) =
      idealFrameDenominator ε y z / y ^ 2 ∧
    -1 + ε ^ 2 * (y⁻¹) ^ 2 + (1 + (y⁻¹) ^ 4) * (ε * y - z * y ^ 2) ^ 2 +
      (y⁻¹) ^ 2 * (-2 * ε * y⁻¹) * (ε * y - z * y ^ 2) = idealFrameNumerator ε y z := by
  constructor <;> simp only [idealFrameDenominator, idealFrameNumerator] <;> field_simp <;> ring

/-- Explicit ideal frame-renewal bounds obtained from the Riccati estimate.
The constants are deliberately generous absolute constants. -/
theorem ideal_frame_bounds
    {ε y z : ℝ} (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 4)
    (hy : 0 ≤ y) (hysmall : y ≤ 1 / 2) (hz : 0 ≤ z) (hzupper : z ≤ 4)
    (herr : |z ^ 2 - 2 / (1 + y ^ 4)| ≤ 360 * ε) :
    1 / 2 ≤ idealFrameDenominator ε y z ∧
      |idealFrameNumerator ε y z - 1| ≤ 730 * ε ∧
      |idealFrameDenominator ε y z / sqrt (1 + y ^ 4) - 1| ≤
        y ^ 4 + ε ^ 2 * y ^ 2 + 8 * ε * y ^ 3 ∧
      |idealFrameNumerator ε y z / idealFrameDenominator ε y z - 1| ≤ 1500 * ε := by
  have hy1 : y ≤ 1 := by linarith
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hy3 : y ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hy hy1 3
  have hy4 : y ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hy hy1 4
  have hy3n : 0 ≤ y ^ 3 := by positivity
  have hy4n : 0 ≤ y ^ 4 := by positivity
  have hDpos : 0 < 1 + y ^ 4 := by positivity
  have hDn : 0 ≤ 1 + y ^ 4 := hDpos.le
  have hTn : 0 ≤ ε ^ 2 * y ^ 2 := by positivity
  have hTsmall : ε ^ 2 * y ^ 2 ≤ 1 / 16 := by
    have hm := mul_le_mul_of_nonneg_left hy2 (sq_nonneg ε)
    nlinarith
  have hTε : ε ^ 2 * y ^ 2 ≤ ε := by
    have hm := mul_le_mul_of_nonneg_left hy2 (sq_nonneg ε)
    nlinarith
  have hUn : 0 ≤ 2 * ε * z * y ^ 3 := by positivity
  have hUlocal : 2 * ε * z * y ^ 3 ≤ 8 * ε * y ^ 3 := by
    have hm := mul_le_mul_of_nonneg_right hzupper (show 0 ≤ 2 * ε * y ^ 3 by positivity)
    nlinarith
  have hUε : 2 * ε * z * y ^ 3 ≤ 8 * ε := by
    have hm := mul_le_mul_of_nonneg_left hy3 (show 0 ≤ 8 * ε by positivity)
    nlinarith
  have hB : 1 / 2 ≤ idealFrameDenominator ε y z := by
    unfold idealFrameDenominator
    nlinarith only [hTsmall, hUn]
  have hroot : 1 ≤ sqrt (1 + y ^ 4) := one_le_sqrt.mpr (by linarith)
  have hrootpos : 0 < sqrt (1 + y ^ 4) := by linarith
  have hrootupper : sqrt (1 + y ^ 4) ≤ 1 + y ^ 4 :=
    sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hDerr : |(1 + y ^ 4) * (z ^ 2 - 2 / (1 + y ^ 4))| ≤ 720 * ε := by
    rw [abs_mul, abs_of_nonneg hDn]
    have hm := mul_le_mul_of_nonneg_left herr hDn
    have hu := mul_le_mul_of_nonneg_right (show 1 + y ^ 4 ≤ 2 by linarith)
      (show 0 ≤ 360 * ε by positivity)
    nlinarith only [hm, hu]
  have hNrewrite : idealFrameNumerator ε y z - 1 =
      (1 + y ^ 4) * (z ^ 2 - 2 / (1 + y ^ 4)) + ε ^ 2 * y ^ 2 - 2 * ε * z * y ^ 3 := by
    unfold idealFrameNumerator
    field_simp
    ring
  have hN : |idealFrameNumerator ε y z - 1| ≤ 730 * ε := by
    rw [hNrewrite]
    obtain ⟨hl, hu⟩ := abs_le.mp hDerr
    apply abs_le.mpr
    constructor <;> nlinarith only [hl, hu, hTn, hTε, hUn, hUε, hε]
  have hA : |idealFrameDenominator ε y z / sqrt (1 + y ^ 4) - 1| ≤
      y ^ 4 + ε ^ 2 * y ^ 2 + 8 * ε * y ^ 3 := by
    have heq : idealFrameDenominator ε y z / sqrt (1 + y ^ 4) - 1 =
        (idealFrameDenominator ε y z - sqrt (1 + y ^ 4)) / sqrt (1 + y ^ 4) := by
      field_simp
    rw [heq, abs_div, abs_of_pos hrootpos]
    apply (div_le_iff₀ hrootpos).mpr
    have hsmall : |idealFrameDenominator ε y z - sqrt (1 + y ^ 4)| ≤
        y ^ 4 + ε ^ 2 * y ^ 2 + 8 * ε * y ^ 3 := by
      unfold idealFrameDenominator
      apply abs_le.mpr
      have h8 : 0 ≤ 8 * ε * y ^ 3 := by positivity
      constructor <;> nlinarith only [hroot, hrootupper, hUlocal, hTn, hUn, hy4n, h8]
    have hm := mul_le_mul_of_nonneg_left hroot
      (show 0 ≤ y ^ 4 + ε ^ 2 * y ^ 2 + 8 * ε * y ^ 3 by positivity)
    nlinarith only [hsmall, hm]
  refine ⟨hB, hN, hA, ?_⟩
  have hBpos : 0 < idealFrameDenominator ε y z := by linarith
  have heq : idealFrameNumerator ε y z / idealFrameDenominator ε y z - 1 =
      (idealFrameNumerator ε y z - idealFrameDenominator ε y z) / idealFrameDenominator ε y z := by
    field_simp
  rw [heq, abs_div, abs_of_pos hBpos]
  apply (div_le_iff₀ hBpos).mpr
  have hdiff : |idealFrameNumerator ε y z - idealFrameDenominator ε y z| ≤ 739 * ε := by
    obtain ⟨hl, hu⟩ := abs_le.mp hN
    unfold idealFrameDenominator
    apply abs_le.mpr
    constructor <;> nlinarith only [hl, hu, hTn, hTε, hUn, hUε]
  have hm := mul_le_mul_of_nonneg_left hB (show 0 ≤ 1500 * ε by positivity)
  nlinarith only [hdiff, hm, hε]

/-- Ideal frame renewal follows from the scalar initial value problem;
the Riccati range and approximation are proved upstream in this file. -/
theorem equation30_ideal_frame_bounds
    {ε : ℝ} {V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hflux : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hV0 : V 0 = 1) (hV₁0 : 0 ≤ V₁ 0) :
    ∀ y, 0 < y → y ≤ 1 / 2 →
      let z := -ε * invertedScalarDeriv ε V V₁ y / invertedScalar ε V y
      1 / 2 ≤ idealFrameDenominator ε y z ∧
        |idealFrameNumerator ε y z - 1| ≤ 730 * ε ∧
        |idealFrameDenominator ε y z / sqrt (1 + y ^ 4) - 1| ≤
          y ^ 4 + ε ^ 2 * y ^ 2 + 8 * ε * y ^ 3 ∧
        |idealFrameNumerator ε y z / idealFrameDenominator ε y z - 1| ≤ 1500 * ε := by
  intro y hy hysmall
  have hr := equation30_inverted_riccati_range hε hεsmall hV hflux hV0 hV₁0 y hy (by linarith)
  have he := equation30_inverted_riccati_error hε hεsmall hV hflux hV0 hV₁0 y hy hysmall
  exact ideal_frame_bounds hε.le hεsmall hy.le hysmall hr.1 hr.2 he

/-- The ideal shear contribution to the target-frame compression has the
required negative sign and reciprocal target-scale lower magnitude. -/
theorem ideal_target_compression
    {H ε x : ℝ} (hH : 0 ≤ H) (hε : 0 ≤ ε) (hx : 1 ≤ x) :
    -2 * H * ε * x ^ 3 / (1 + x ^ 4) ≤ -H * ε / x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hDpos : 0 < 1 + x ^ 4 := by positivity
  apply (div_le_div_iff₀ hDpos hxpos).mpr
  have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx
  have hp := mul_nonneg (mul_nonneg hH hε) (sub_nonneg.mpr hx4)
  nlinarith

end EulerPacketGrowth

end

section

/-!
Relative perturbation estimates for the finite-dimensional scalar ODE in the
Euler packet proposal.  These results do not assert the PDE packet lemma.
-/

namespace EulerPacketPerturbation

open Set Filter Real EulerPacketGrowth
open scoped Topology

/-- A compact-interval Volterra absorption estimate with an explicit factor
of two and no exponential loss. -/
theorem integral_absorb
    {g : ℝ → ℝ} {a b A K : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hgn : ∀ t ∈ Icc a b, 0 ≤ g t) (hK : 0 ≤ K)
    (hsmall : K * (b - a) ≤ 1 / 2)
    (hineq : ∀ t ∈ Icc a b, g t ≤ A + K * ∫ s in a..t, g s) :
    ∀ t ∈ Icc a b, g t ≤ 2 * A := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩ hg
  have hsubset : uIcc a c ⊆ Icc a b := by
    rw [uIcc_of_le hc.1]
    exact Icc_subset_Icc le_rfl hc.2
  have hgi : IntervalIntegrable g MeasureTheory.volume a c :=
    (hg.mono hsubset).intervalIntegrable
  have hi := intervalIntegral.integral_mono_on hc.1 hgi
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => g c) MeasureTheory.volume a c)
    (fun t ht => hmax (Icc_subset_Icc le_rfl hc.2 ht))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hKi := mul_le_mul_of_nonneg_left hi hK
  have hKc : K * (c - a) ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_left hc.2 hK
    nlinarith
  have hmaxn : 0 ≤ g c := hgn c hc
  have hscaled := mul_le_mul_of_nonneg_right hKc hmaxn
  have hgc : g c ≤ 2 * A := by nlinarith [hineq c hc]
  intro t ht
  exact (hmax ht).trans hgc

/-- Absorbing a Duhamel inequality after division by a positive reference
solution.  This preserves relative rather than absolute control. -/
theorem relative_integral_absorb
    {f U : ℝ → ℝ} {a b A K : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hU : ContinuousOn U (Icc a b))
    (hfn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hUp : ∀ t ∈ Icc a b, 0 < U t)
    (hK : 0 ≤ K) (hsmall : K * (b - a) ≤ 1 / 2)
    (hineq : ∀ t ∈ Icc a b,
      f t ≤ U t * (A + K * ∫ s in a..t, f s / U s)) :
    ∀ t ∈ Icc a b, f t ≤ 2 * A * U t := by
  have hg := integral_absorb (g := fun t => f t / U t) (A := A) (K := K) hab
    (hf.div hU (fun t ht => ne_of_gt (hUp t ht)))
    (fun t ht => div_nonneg (hfn t ht) (hUp t ht).le) hK hsmall
    (fun t ht => by
      apply (div_le_iff₀ (hUp t ht)).mpr
      convert! hineq t ht using 1
      ring)
  intro t ht
  exact (div_le_iff₀ (hUp t ht)).mp (hg t ht)

/-- The Wronskian of a homogeneous solution and a forced solution obeys an
exact first-order forcing identity. -/
theorem forced_wronskian_derivative
    {D c u u₁ Y Y₁ f g : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (u₁ t) t)
    (hfu : HasDerivAt (fun s => D s * u₁ s) (c t * u t) t)
    (hY : HasDerivAt Y (Y₁ t + f t) t)
    (hfY : HasDerivAt (fun s => D s * Y₁ s) (c t * Y t + D t * g t) t) :
    HasDerivAt (fun s => u s * (D s * Y₁ s) - (D s * u₁ s) * Y s)
      (D t * (u t * g t - u₁ t * f t)) t := by
  apply ((hu.mul hfY).sub (hfu.mul hY)).congr_deriv
  ring

/-- The integrated forced Wronskian identity. -/
theorem forced_wronskian_integral
    {D c u u₁ Y Y₁ f g : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * u₁ s) (c t * u t) t)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => D s * Y₁ s) (c t * Y t + D t * g t) t)
    (hDc : ContinuousOn D (Icc a b)) (hu₁c : ContinuousOn u₁ (Icc a b))
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) :
    ∀ t ∈ Icc a b,
      u t * (D t * Y₁ t) - (D t * u₁ t) * Y t =
        u a * (D a * Y₁ a) - (D a * u₁ a) * Y a +
          ∫ s in a..t, D s * (u s * g s - u₁ s * f s) := by
  intro t ht
  have huc : ContinuousOn u (Icc a b) := fun s hs => (hu s hs).continuousAt.continuousWithinAt
  have hcont := hDc.mul ((huc.mul hgc).sub (hu₁c.mul hfc))
  have hsubset : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have hint := (hcont.mono hsubset).intervalIntegrable (μ := MeasureTheory.volume)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => forced_wronskian_derivative (hu s (hsubset hs)) (hfu s (hsubset hs))
      (hY s (hsubset hs)) (hfY s (hsubset hs))) hint
  linarith

/-- Variation of constants from two homogeneous solutions whose Wronskian
flux is normalized to one.  This handles forcing in both state components. -/
theorem forced_variation_of_constants
    {D c u u₁ v v₁ Y Y₁ f g : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * u₁ s) (c t * u t) t)
    (hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * v₁ s) (c t * v t) t)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => D s * Y₁ s) (c t * Y t + D t * g t) t)
    (hDc : ContinuousOn D (Icc a b)) (hu₁c : ContinuousOn u₁ (Icc a b))
    (hv₁c : ContinuousOn v₁ (Icc a b))
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hW0 : u a * (D a * v₁ a) - (D a * u₁ a) * v a = 1) :
    ∀ t ∈ Icc a b,
      let A := u a * (D a * Y₁ a) - (D a * u₁ a) * Y a +
        ∫ s in a..t, D s * (u s * g s - u₁ s * f s)
      let B := v a * (D a * Y₁ a) - (D a * v₁ a) * Y a +
        ∫ s in a..t, D s * (v s * g s - v₁ s * f s)
      Y t = v t * A - u t * B ∧ Y₁ t = v₁ t * A - u₁ t * B := by
  intro t ht
  have hWu := forced_wronskian_integral hu hfu hY hfY hDc hu₁c hfc hgc t ht
  have hWv := forced_wronskian_integral hv hfv hY hfY hDc hv₁c hfc hgc t ht
  have hW := flux_wronskian_constant hu hv hfu hfv t ht
  rw [hW0] at hW
  dsimp only
  rw [← hWu, ← hWv]
  constructor
  · nlinarith [congrArg (fun r : ℝ => r * Y t) hW]
  · nlinarith [congrArg (fun r : ℝ => r * Y₁ t) hW]

/-- First displacement component of the scalar fundamental propagator. -/
def kernel11 (D u u₁ v v₁ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  D s * (u t * v₁ s - v t * u₁ s)

/-- First velocity component of the scalar fundamental propagator. -/
def kernel12 (D u v : ℝ → ℝ) (t s : ℝ) : ℝ :=
  D s * (v t * u s - u t * v s)

/-- Second displacement component of the scalar fundamental propagator. -/
def kernel21 (D u₁ v₁ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  D s * (u₁ t * v₁ s - v₁ t * u₁ s)

/-- Second velocity component of the scalar fundamental propagator. -/
def kernel22 (D u u₁ v v₁ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  D s * (v₁ t * u s - u₁ t * v s)

/-- Duhamel's formula in component form, with an explicitly defined
fundamental kernel. -/
theorem forced_kernel_formula
    {D c u u₁ v v₁ Y Y₁ f g : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v₁ t) t)
    (hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * u₁ s) (c t * u t) t)
    (hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s => D s * v₁ s) (c t * v t) t)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => D s * Y₁ s) (c t * Y t + D t * g t) t)
    (hDc : ContinuousOn D (Icc a b)) (hu₁c : ContinuousOn u₁ (Icc a b))
    (hv₁c : ContinuousOn v₁ (Icc a b))
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hW0 : u a * (D a * v₁ a) - (D a * u₁ a) * v a = 1) :
    ∀ t ∈ Icc a b,
      Y t = kernel11 D u u₁ v v₁ t a * Y a + kernel12 D u v t a * Y₁ a +
        ∫ s in a..t, kernel11 D u u₁ v v₁ t s * f s + kernel12 D u v t s * g s ∧
      Y₁ t = kernel21 D u₁ v₁ t a * Y a + kernel22 D u u₁ v v₁ t a * Y₁ a +
        ∫ s in a..t, kernel21 D u₁ v₁ t s * f s + kernel22 D u u₁ v v₁ t s * g s := by
  intro t ht
  have huc : ContinuousOn u (Icc a b) := fun s hs => (hu s hs).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Icc a b) := fun s hs => (hv s hs).continuousAt.continuousWithinAt
  have hsubset : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have hIu := ((hDc.mul ((huc.mul hgc).sub (hu₁c.mul hfc))).mono hsubset).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hIv := ((hDc.mul ((hvc.mul hgc).sub (hv₁c.mul hfc))).mono hsubset).intervalIntegrable
    (μ := MeasureTheory.volume)
  change IntervalIntegrable (fun s => D s * (u s * g s - u₁ s * f s)) MeasureTheory.volume a t at hIu
  change IntervalIntegrable (fun s => D s * (v s * g s - v₁ s * f s)) MeasureTheory.volume a t at hIv
  have hInt (A B : ℝ) :
      (∫ s in a..t, D s * (A * v₁ s - B * u₁ s) * f s +
        D s * (B * u s - A * v s) * g s) =
      B * (∫ s in a..t, D s * (u s * g s - u₁ s * f s)) -
        A * (∫ s in a..t, D s * (v s * g s - v₁ s * f s)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hIu.const_mul B) (hIv.const_mul A)]
    congr 1
    ext s
    ring
  have hvar := forced_variation_of_constants hu hv hfu hfv hY hfY hDc hu₁c hv₁c hfc hgc hW0 t ht
  dsimp only at hvar
  constructor
  · unfold kernel11 kernel12
    rw [hInt (u t) (v t), hvar.1]
    ring
  · unfold kernel21 kernel22
    rw [hInt (u₁ t) (v₁ t), hvar.2]
    ring

/-- Linear combinations of homogeneous scalar solutions are homogeneous. -/
theorem linear_combination_solution
    {D c u u₁ v v₁ : ℝ → ℝ} {t A B : ℝ}
    (hu : HasDerivAt u (u₁ t) t) (hv : HasDerivAt v (v₁ t) t)
    (hfu : HasDerivAt (fun s => D s * u₁ s) (c t * u t) t)
    (hfv : HasDerivAt (fun s => D s * v₁ s) (c t * v t) t) :
    HasDerivAt (fun s => A * u s + B * v s) (A * u₁ t + B * v₁ t) t ∧
    HasDerivAt (fun s => D s * (A * u₁ s + B * v₁ s))
      (c t * (A * u t + B * v t)) t := by
  constructor
  · exact (hu.const_mul A).add (hv.const_mul B)
  · convert! (hfu.const_mul A).add (hfv.const_mul B) using 1
    · ext s
      dsimp only [Pi.add_apply]
      ring
    · ring

/-- The ideal fundamental kernel inherits the relative propagator bound
in each column. -/
theorem equation30_kernel_bound
    {ε Θ : ℝ} {U U₁ V V₁ : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hfluxV : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) (hV₁0 : V₁ 0 = 1) :
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ Θ →
      let D := fun r => 1 + (ε ^ 2 * r ^ 2) ^ 2
      |kernel11 D U U₁ V V₁ t s| + |kernel21 D U₁ V₁ t s| ≤
        20 * Θ ^ 8 * (U t / U s) ∧
      |kernel12 D U V t s| + |kernel22 D U U₁ V V₁ t s| ≤
        20 * Θ ^ 8 * (U t / U s) := by
  intro s t hs hst ht
  let D : ℝ → ℝ := fun r => 1 + (ε ^ 2 * r ^ 2) ^ 2
  let c : ℝ → ℝ := fun r => 2 * (1 - ε ^ 2 * (ε ^ 2 * r ^ 2))
  have hW : U s * (D s * V₁ s) - (D s * U₁ s) * V s = 1 := by
    have hw := flux_wronskian_constant
      (a := 0) (b := s) (D := D) (c := c)
      (fun r hr => hU r hr.1) (fun r hr => hV r hr.1)
      (fun r hr => hfluxU r hr.1) (fun r hr => hfluxV r hr.1) s ⟨hs, le_rfl⟩
    simpa [D, hU0, hU₁0, hV₁0] using hw
  have hlin (A B : ℝ) :
      |A * U t + B * V t| + |A * U₁ t + B * V₁ t| ≤
        20 * Θ ^ 8 * (U t / U s) *
          (|A * U s + B * V s| + |A * U₁ s + B * V₁ s|) := by
    exact equation30_relative_propagator hε hεsmall hΘ hs hst ht hU hfluxU hU0 hU₁0
      (fun r hr => (linear_combination_solution (A := A) (B := B) (D := D) (c := c)
        (hU r (hs.trans hr.1)) (hV r (hs.trans hr.1))
        (hfluxU r (hs.trans hr.1)) (hfluxV r (hs.trans hr.1))).1)
      (fun r hr => (linear_combination_solution (A := A) (B := B) (D := D) (c := c)
        (hU r (hs.trans hr.1)) (hV r (hs.trans hr.1))
        (hfluxU r (hs.trans hr.1)) (hfluxV r (hs.trans hr.1))).2)
  constructor
  · have hb := hlin (D s * V₁ s) (-(D s * U₁ s))
    have hfirst : D s * V₁ s * U s + -(D s * U₁ s) * V s = 1 := by nlinarith [hW]
    have hsecond : D s * V₁ s * U₁ s + -(D s * U₁ s) * V₁ s = 0 := by ring
    rw [hfirst, hsecond] at hb
    norm_num at hb
    convert! hb using 1
    congr 2 <;> dsimp [kernel11, kernel21, D] <;> ring
  · have hb := hlin (-(D s * V s)) (D s * U s)
    have hfirst : -(D s * V s) * U s + D s * U s * V s = 0 := by ring
    have hsecond : -(D s * V s) * U₁ s + D s * U s * V₁ s = 1 := by nlinarith [hW]
    rw [hfirst, hsecond] at hb
    norm_num at hb
    convert! hb using 1
    congr 2 <;> dsimp [kernel12, kernel22, D] <;> ring

/-- The induced sum-of-absolute-values bound from two column bounds. -/
theorem two_column_bound {a b c d x y C : ℝ}
    (h1 : |a| + |c| ≤ C) (h2 : |b| + |d| ≤ C) :
    |a * x + b * y| + |c * x + d * y| ≤ C * (|x| + |y|) := by
  have hfirst := abs_add_le (a * x) (b * y)
  have hsecond := abs_add_le (c * x) (d * y)
  simp only [abs_mul] at hfirst hsecond
  have hx := mul_le_mul_of_nonneg_right h1 (abs_nonneg x)
  have hy := mul_le_mul_of_nonneg_right h2 (abs_nonneg y)
  nlinarith

/-- Passing from Duhamel's formula and relative kernel bounds to a scalar
relative integral inequality, with the forcing in both components. -/
theorem kernel_integral_bound
    {K11 K12 K21 K22 f g U : ℝ → ℝ} {a b y0 y₁0 y y₁ C : ℝ}
    (hab : a ≤ b)
    (h11 : ContinuousOn K11 (Icc a b)) (h12 : ContinuousOn K12 (Icc a b))
    (h21 : ContinuousOn K21 (Icc a b)) (h22 : ContinuousOn K22 (Icc a b))
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hUc : ContinuousOn U (Icc a b)) (hUp : ∀ s ∈ Icc a b, 0 < U s)
    (hcol1 : ∀ s ∈ Icc a b, |K11 s| + |K21 s| ≤ C * (U b / U s))
    (hcol2 : ∀ s ∈ Icc a b, |K12 s| + |K22 s| ≤ C * (U b / U s))
    (hy : y = K11 a * y0 + K12 a * y₁0 + ∫ s in a..b, K11 s * f s + K12 s * g s)
    (hy₁ : y₁ = K21 a * y0 + K22 a * y₁0 + ∫ s in a..b, K21 s * f s + K22 s * g s) :
    |y| + |y₁| ≤ C * (U b / U a) * (|y0| + |y₁0|) +
      C * U b * ∫ s in a..b, (|f s| + |g s|) / U s := by
  have hc1 := (h11.mul hfc).add (h12.mul hgc)
  have hc2 := (h21.mul hfc).add (h22.mul hgc)
  have hi1 : IntervalIntegrable (fun s => |K11 s * f s + K12 s * g s|)
      MeasureTheory.volume a b := hc1.abs.intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun s => |K21 s * f s + K22 s * g s|)
      MeasureTheory.volume a b := hc2.abs.intervalIntegrable_of_Icc hab
  have hsum : IntervalIntegrable
      (fun s => |K11 s * f s + K12 s * g s| + |K21 s * f s + K22 s * g s|)
      MeasureTheory.volume a b := hi1.add hi2
  have hquot : ContinuousOn (fun s => (|f s| + |g s|) / U s) (Icc a b) :=
    (hfc.abs.add hgc.abs).div hUc (fun s hs => ne_of_gt (hUp s hs))
  have hmajor : IntervalIntegrable (fun s => (C * U b) * ((|f s| + |g s|) / U s))
      MeasureTheory.volume a b :=
    (hquot.intervalIntegrable_of_Icc hab).const_mul (C * U b)
  have hpoint : ∀ s ∈ Icc a b,
      |K11 s * f s + K12 s * g s| + |K21 s * f s + K22 s * g s| ≤
        C * U b * ((|f s| + |g s|) / U s) := by
    intro s hs
    convert! two_column_bound (x := f s) (y := g s) (hcol1 s hs) (hcol2 s hs) using 1
    ring
  have hmono := intervalIntegral.integral_mono_on hab hsum hmajor hpoint
  rw [intervalIntegral.integral_const_mul] at hmono
  have hI : |∫ s in a..b, K11 s * f s + K12 s * g s| +
      |∫ s in a..b, K21 s * f s + K22 s * g s| ≤
      ∫ s in a..b, |K11 s * f s + K12 s * g s| + |K21 s * f s + K22 s * g s| := by
    rw [intervalIntegral.integral_add hi1 hi2]
    exact add_le_add (intervalIntegral.abs_integral_le_integral_abs hab)
      (intervalIntegral.abs_integral_le_integral_abs hab)
  have hbase := two_column_bound (x := y0) (y := y₁0)
    (hcol1 a ⟨le_rfl, hab⟩) (hcol2 a ⟨le_rfl, hab⟩)
  have hfirst : |y| ≤ |K11 a * y0 + K12 a * y₁0| +
      |∫ s in a..b, K11 s * f s + K12 s * g s| := by rw [hy]; exact abs_add_le _ _
  have hsecond : |y₁| ≤ |K21 a * y0 + K22 a * y₁0| +
      |∫ s in a..b, K21 s * f s + K22 s * g s| := by rw [hy₁]; exact abs_add_le _ _
  linarith

/-- Duhamel's inequality for the exact scalar ODE, measured relative to the
zero-slope reference solution.  The forcing may occur in both components. -/
theorem equation30_forced_bound
    {ε Θ a b : ℝ} {U U₁ V V₁ Y Y₁ f g : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hb : b ≤ Θ)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hfluxV : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) (hV₁0 : V₁ 0 = 1)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) :
    ∀ t ∈ Icc a b,
      |Y t| + |Y₁ t| ≤ 20 * Θ ^ 8 * (U t / U a) * (|Y a| + |Y₁ a|) +
        20 * Θ ^ 8 * U t * ∫ s in a..t, (|f s| + |g s|) / U s := by
  let D : ℝ → ℝ := fun r => 1 + (ε ^ 2 * r ^ 2) ^ 2
  let c : ℝ → ℝ := fun r => 2 * (1 - ε ^ 2 * (ε ^ 2 * r ^ 2))
  have hUc : ContinuousOn U (Icc a b) :=
    fun t ht => (hU t (ha.trans ht.1)).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc a b) :=
    fun t ht => (hV t (ha.trans ht.1)).continuousAt.continuousWithinAt
  have hU₁c : ContinuousOn U₁ (Icc a b) :=
    fun t ht => (equation30_second_derivative (hfluxU t (ha.trans ht.1))).continuousAt.continuousWithinAt
  have hV₁c : ContinuousOn V₁ (Icc a b) :=
    fun t ht => (equation30_second_derivative (hfluxV t (ha.trans ht.1))).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Icc a b) := by fun_prop
  have hW : U a * (D a * V₁ a) - (D a * U₁ a) * V a = 1 := by
    have hw := flux_wronskian_constant
      (a := 0) (b := a) (D := D) (c := c)
      (fun r hr => hU r hr.1) (fun r hr => hV r hr.1)
      (fun r hr => hfluxU r hr.1) (fun r hr => hfluxV r hr.1) a ⟨ha, le_rfl⟩
    simpa [D, hU0, hU₁0, hV₁0] using hw
  have hformula := forced_kernel_formula
    (D := D) (c := c)
    (fun r hr => hU r (ha.trans hr.1)) (fun r hr => hV r (ha.trans hr.1))
    (fun r hr => hfluxU r (ha.trans hr.1)) (fun r hr => hfluxV r (ha.trans hr.1))
    hY hfluxY hDc hU₁c hV₁c hfc hgc hW
  have hUp := equation30_global_positive hε hεsmall hU hfluxU hU0 (by rw [hU₁0])
  have hkernel := equation30_kernel_bound hε hεsmall hΘ hU hV hfluxU hfluxV hU0 hU₁0 hV₁0
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hUc' := hUc.mono hsub
  have hVc' := hVc.mono hsub
  have hU₁c' := hU₁c.mono hsub
  have hV₁c' := hV₁c.mono hsub
  have hDc' := hDc.mono hsub
  have h11 : ContinuousOn (kernel11 D U U₁ V V₁ t) (Icc a t) := by
    unfold kernel11
    exact hDc'.mul ((continuousOn_const.mul hV₁c').sub (continuousOn_const.mul hU₁c'))
  have h12 : ContinuousOn (kernel12 D U V t) (Icc a t) := by
    unfold kernel12
    exact hDc'.mul ((continuousOn_const.mul hUc').sub (continuousOn_const.mul hVc'))
  have h21 : ContinuousOn (kernel21 D U₁ V₁ t) (Icc a t) := by
    unfold kernel21
    exact hDc'.mul ((continuousOn_const.mul hV₁c').sub (continuousOn_const.mul hU₁c'))
  have h22 : ContinuousOn (kernel22 D U U₁ V V₁ t) (Icc a t) := by
    unfold kernel22
    exact hDc'.mul ((continuousOn_const.mul hUc').sub (continuousOn_const.mul hVc'))
  exact kernel_integral_bound ht.1 h11 h12 h21 h22 (hfc.mono hsub) (hgc.mono hsub) hUc'
    (fun s hs => hUp s (ha.trans hs.1))
    (fun s hs => (hkernel s t (ha.trans hs.1) hs.2 (ht.2.trans hb)).1)
    (fun s hs => (hkernel s t (ha.trans hs.1) hs.2 (ht.2.trans hb)).2)
    (hformula t ht).1 (hformula t ht).2

/-- Continuity of the second state component follows from continuity of its
nonvanishing flux coefficient and of the flux. -/
theorem continuousOn_of_flux
    {D f : ℝ → ℝ} {S : Set ℝ}
    (hD : ContinuousOn D S) (hf : ContinuousOn (fun t => D t * f t) S)
    (hDn : ∀ t ∈ S, D t ≠ 0) : ContinuousOn f S := by
  apply (hf.div hD hDn).congr
  intro t ht
  change f t = D t * f t / D t
  field_simp [hDn t ht]

/-- A sufficiently small perturbation grows by at most twice the ideal
relative propagator bound.  Smallness is an explicit interval inequality. -/
theorem equation30_perturbed_bound
    {ε Θ a b δ : ℝ} {U U₁ V V₁ Y Y₁ f g : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ) (hδ : 0 ≤ δ)
    (hsmall : 20 * Θ ^ 8 * δ * (b - a) ≤ 1 / 2)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hfluxV : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) (hV₁0 : V₁ 0 = 1)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hforcing : ∀ t ∈ Icc a b, |f t| + |g t| ≤ δ * (|Y t| + |Y₁ t|)) :
    ∀ t ∈ Icc a b,
      |Y t| + |Y₁ t| ≤ 40 * Θ ^ 8 * (U t / U a) * (|Y a| + |Y₁ a|) := by
  have hUp := equation30_global_positive hε hεsmall hU hfluxU hU0 (by rw [hU₁0])
  have hUa : 0 < U a := hUp a ha
  have hUc : ContinuousOn U (Icc a b) := fun t ht => (hU t (ha.trans ht.1)).continuousAt.continuousWithinAt
  have hYc : ContinuousOn Y (Icc a b) := fun t ht => (hY t ht).continuousAt.continuousWithinAt
  have hY₁c : ContinuousOn Y₁ (Icc a b) := continuousOn_of_flux
    (D := fun s => 1 + (ε ^ 2 * s ^ 2) ^ 2) (by fun_prop)
    (fun t ht => (hfluxY t ht).continuousAt.continuousWithinAt)
    (fun _ _ => ne_of_gt (by positivity))
  have hNc := hYc.abs.add hY₁c.abs
  have hforcingBound := equation30_forced_bound hε hεsmall hΘ ha hb hU hV hfluxU hfluxV
    hU0 hU₁0 hV₁0 hY hfluxY hfc hgc
  have hineq : ∀ t ∈ Icc a b,
      |Y t| + |Y₁ t| ≤ U t *
        (20 * Θ ^ 8 * (|Y a| + |Y₁ a|) / U a +
          (20 * Θ ^ 8 * δ) * ∫ s in a..t, (|Y s| + |Y₁ s|) / U s) := by
    intro t ht
    have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hFcont := (hfc.abs.add hgc.abs).div hUc (fun s hs => ne_of_gt (hUp s (ha.trans hs.1)))
    have hNcont := hNc.div hUc (fun s hs => ne_of_gt (hUp s (ha.trans hs.1)))
    have hFi : IntervalIntegrable (fun s => (|f s| + |g s|) / U s) MeasureTheory.volume a t :=
      (hFcont.mono hsub).intervalIntegrable
    have hNi : IntervalIntegrable (fun s => δ * ((|Y s| + |Y₁ s|) / U s))
        MeasureTheory.volume a t := ((hNcont.mono hsub).intervalIntegrable).const_mul δ
    have hpoint : ∀ s ∈ Icc a t,
        (|f s| + |g s|) / U s ≤ δ * ((|Y s| + |Y₁ s|) / U s) := by
      intro s hs
      have hsab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      have hm := div_le_div_of_nonneg_right (hforcing s hsab) (hUp s (ha.trans hs.1)).le
      convert! hm using 1
      ring
    have hi := intervalIntegral.integral_mono_on ht.1 hFi hNi hpoint
    rw [intervalIntegral.integral_const_mul] at hi
    have hUt : 0 < U t := hUp t (ha.trans ht.1)
    have hscaled := mul_le_mul_of_nonneg_left hi
      (show 0 ≤ 20 * Θ ^ 8 * U t by positivity)
    calc
      |Y t| + |Y₁ t| ≤ 20 * Θ ^ 8 * (U t / U a) * (|Y a| + |Y₁ a|) +
          20 * Θ ^ 8 * U t * ∫ s in a..t, (|f s| + |g s|) / U s := hforcingBound t ht
      _ ≤ 20 * Θ ^ 8 * (U t / U a) * (|Y a| + |Y₁ a|) +
          20 * Θ ^ 8 * U t * (δ * ∫ s in a..t, (|Y s| + |Y₁ s|) / U s) :=
        add_le_add le_rfl hscaled
      _ = _ := by ring
  have hresult := relative_integral_absorb
    (f := fun t => |Y t| + |Y₁ t|) (U := U)
    (A := 20 * Θ ^ 8 * (|Y a| + |Y₁ a|) / U a) (K := 20 * Θ ^ 8 * δ)
    hab hNc hUc (fun _ _ => by positivity) (fun t ht => hUp t (ha.trans ht.1))
    (by positivity) hsmall hineq
  intro t ht
  convert! hresult t ht using 1
  ring

/-- Quantitative difference from an ideal solution.  A perturbation of
size `δ = O(e Θ^12)` produces the source's `O(e Θ^29)` relative error. -/
theorem equation30_perturbed_difference_bound
    {ε Θ a b δ : ℝ} {U U₁ V V₁ Y Y₁ Z Z₁ f g : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Θ) (hδ : 0 ≤ δ)
    (hsmall : 20 * Θ ^ 8 * δ * (b - a) ≤ 1 / 2)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hfluxV : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) (hV₁0 : V₁ 0 = 1)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (hZ : ∀ t ∈ Icc a b, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hforcing : ∀ t ∈ Icc a b, |f t| + |g t| ≤ δ * (|Y t| + |Y₁ t|)) :
    ∀ t ∈ Icc a b,
      |Y t - Z t| + |Y₁ t - Z₁ t| ≤
        20 * Θ ^ 8 * (U t / U a) * (|Y a - Z a| + |Y₁ a - Z₁ a|) +
          800 * δ * Θ ^ 17 * (U t / U a) * (|Y a| + |Y₁ a|) := by
  have hUp := equation30_global_positive hε hεsmall hU hfluxU hU0 (by rw [hU₁0])
  have hUa : 0 < U a := hUp a ha
  have hUc : ContinuousOn U (Icc a b) := fun t ht => (hU t (ha.trans ht.1)).continuousAt.continuousWithinAt
  have hpert := equation30_perturbed_bound hε hεsmall hΘ ha hab hb hδ hsmall
    hU hV hfluxU hfluxV hU0 hU₁0 hV₁0 hY hfluxY hfc hgc hforcing
  have hE : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => Y s - Z s) ((Y₁ t - Z₁ t) + f t) t := by
    intro t ht
    apply ((hY t ht).sub (hZ t ht)).congr_deriv
    ring
  have hfluxE : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * (Y₁ s - Z₁ s))
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * (Y t - Z t) +
          (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t := by
    intro t ht
    convert! (hfluxY t ht).sub (hfluxZ t ht) using 1
    · ext s
      dsimp only [Pi.sub_apply]
      ring
    · ring
  have hforced := equation30_forced_bound hε hεsmall hΘ ha hb hU hV hfluxU hfluxV
    hU0 hU₁0 hV₁0 hE hfluxE hfc hgc
  intro t ht
  have hUt : 0 < U t := hUp t (ha.trans ht.1)
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have hFcont := (hfc.abs.add hgc.abs).div hUc (fun s hs => ne_of_gt (hUp s (ha.trans hs.1)))
  have hFi : IntervalIntegrable (fun s => (|f s| + |g s|) / U s) MeasureTheory.volume a t :=
    (hFcont.mono hsub).intervalIntegrable
  have hpoint : ∀ s ∈ Icc a t,
      (|f s| + |g s|) / U s ≤ 40 * δ * Θ ^ 8 * (|Y a| + |Y₁ a|) / U a := by
    intro s hs
    have hsab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    have hspos := hUp s (ha.trans hs.1)
    apply (div_le_iff₀ hspos).mpr
    have hm := (hforcing s hsab).trans (mul_le_mul_of_nonneg_left (hpert s hsab) hδ)
    convert! hm using 1
    ring
  have hi := intervalIntegral.integral_mono_on ht.1 hFi
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => 40 * δ * Θ ^ 8 * (|Y a| + |Y₁ a|) / U a) MeasureTheory.volume a t) hpoint
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hscaled := mul_le_mul_of_nonneg_left hi (show 0 ≤ 20 * Θ ^ 8 * U t by positivity)
  have hduration : t - a ≤ Θ := by linarith [ht.2]
  have hlast : 20 * Θ ^ 8 * U t *
      ((t - a) * (40 * δ * Θ ^ 8 * (|Y a| + |Y₁ a|) / U a)) ≤
      800 * δ * Θ ^ 17 * (U t / U a) * (|Y a| + |Y₁ a|) := by
    have hm := mul_le_mul_of_nonneg_left hduration
      (show 0 ≤ 800 * δ * Θ ^ 16 * (U t / U a) * (|Y a| + |Y₁ a|) by positivity)
    convert! hm using 1 <;> ring
  exact (hforced t ht).trans (add_le_add le_rfl (hscaled.trans hlast))

/-- The explicit `Θ^29` relative error bound in the source's normalization.
Its `Θ^21` smallness condition follows from the exact Duhamel argument above. -/
theorem equation30_relative_error_order29
    {ε Θ b e lam : ℝ} {U U₁ V V₁ Y Y₁ Z Z₁ f g : ℝ → ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hb0 : 0 ≤ b) (hb : b ≤ Θ) (he : 0 ≤ e) (hlam : 0 ≤ lam)
    (hsmall : 40 * e * Θ ^ 21 ≤ 1)
    (hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (hfluxV : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (hU0 : U 0 = 1) (hU₁0 : U₁ 0 = 0) (hV₁0 : V₁ 0 = 1)
    (hY : ∀ t ∈ Icc 0 b, HasDerivAt Y (Y₁ t + f t) t)
    (hfluxY : ∀ t ∈ Icc 0 b,
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (hZ : ∀ t ∈ Icc 0 b, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc 0 b,
      HasDerivAt (fun s => (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
    (hY0 : Y 0 = 1) (hY₁0 : Y₁ 0 = lam) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam)
    (hfc : ContinuousOn f (Icc 0 b)) (hgc : ContinuousOn g (Icc 0 b))
    (hforcing : ∀ t ∈ Icc 0 b, |f t| + |g t| ≤ (e * Θ ^ 12) * (|Y t| + |Y₁ t|)) :
    ∀ t ∈ Icc 0 b,
      |Y t - Z t| + |Y₁ t - Z₁ t| ≤ 800 * e * Θ ^ 29 * (1 + lam) * U t := by
  have hΘ0 : 0 ≤ Θ := le_trans zero_le_one hΘ
  have hδ : 0 ≤ e * Θ ^ 12 := by positivity
  have hsmall' : 20 * Θ ^ 8 * (e * Θ ^ 12) * (b - 0) ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 20 * e * Θ ^ 20 by positivity)
    nlinarith
  have hdiff := equation30_perturbed_difference_bound hε hεsmall hΘ
    (by norm_num : (0 : ℝ) ≤ 0) hb0 hb hδ hsmall'
    hU hV hfluxU hfluxV hU0 hU₁0 hV₁0 hY hfluxY hZ hfluxZ hfc hgc hforcing
  intro t ht
  have hd := hdiff t ht
  simp only [hY0, hY₁0, hZ0, hZ₁0, hU0, sub_self, abs_zero, zero_add,
    mul_zero, add_zero, div_one, abs_one, abs_of_nonneg hlam] at hd
  convert! hd using 1
  ring

end EulerPacketPerturbation

end

section

/-!
The triangular ray system and its perturbation estimates.  These results
derive ray closeness from the differential equations and coefficient errors.
-/

end
end


