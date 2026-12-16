-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap.intervalDomainM_agmon_absorbed_of_lp_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:50.295362+00:00
-- url     : https://prove2.me/submissions/c21f5aa4-f56d-481f-872e-b2362af9f6b1

import Definitions.hex_51.hex_01.Def_Chemotaxis_PDE_Interval_IntervalDomainExistence
import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_c9.hex_82.Def_Chemotaxis_Paper2_IntervalDomainMLpTimeLeibniz
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_c0.hex_38.Thm_Chemotaxis_IntervalDomainExistence_MoserAgmonInequality_scalar_seed_agmon_absorb

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set intervalIntegral
open scoped ENNReal Interval
noncomputable section
namespace Chemotaxis.GagliardoNirenberg
open Real
/-- Cauchy-Schwarz for interval integrals, squared form. -/
theorem sq_integral_abs_mul_le
    {L : ℝ} (hL : 0 < L)
    {f g : ℝ → ℝ}
    (hf_sq : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hg_sq : IntervalIntegrable (fun y => g y ^ 2) volume 0 L)
    (hfg : IntervalIntegrable (fun y => |f y * g y|) volume 0 L) :
    (∫ y in (0 : ℝ)..L, |f y * g y|) ^ 2 ≤
      (∫ y in (0 : ℝ)..L, f y ^ 2) * (∫ y in (0 : ℝ)..L, g y ^ 2) := by
  set A := ∫ y in (0 : ℝ)..L, f y ^ 2 with hA_def
  set B := ∫ y in (0 : ℝ)..L, |f y * g y| with hB_def
  set C := ∫ y in (0 : ℝ)..L, g y ^ 2 with hC_def
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hL.le (fun u _ => abs_nonneg _)
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  -- Discriminant trick: 0 <= ∫(|f| - t|g|)^2 = A - 2tB + t^2C.
  suffices hdisc : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C by
    by_cases hC_pos : 0 < C
    · have h := hdisc (B / C)
      nlinarith [sq_nonneg (B - B / C * C), div_mul_cancel₀ B (ne_of_gt hC_pos)]
    · have hC0 : C = 0 := le_antisymm (not_lt.mp hC_pos) hC_nn
      rw [hC0, mul_zero]
      suffices hB0 : B = 0 by rw [hB0]; simp
      by_contra hBne
      have hBp : 0 < B := hB_nn.lt_of_ne' hBne
      have h := hdisc ((A + 1) / (2 * B))
      have h2B_ne : (2 : ℝ) * B ≠ 0 := by positivity
      nlinarith [div_mul_cancel₀ (A + 1) h2B_ne]
  intro t
  have heq : ∀ y, (|f y| - t * |g y|) ^ 2 =
      f y ^ 2 - 2 * t * (|f y| * |g y|) + t ^ 2 * g y ^ 2 := by
    intro y
    nlinarith [sq_abs (f y), sq_abs (g y), sq_nonneg (|f y| - t * |g y|)]
  have habs_eq : ∀ y, |f y| * |g y| = |f y * g y| := fun y => (abs_mul _ _).symm
  have h_integrand_eq : ∀ y,
      (|f y| - t * |g y|) ^ 2 =
        f y ^ 2 + (-(2 * t) * |f y * g y| + t ^ 2 * g y ^ 2) := by
    intro y
    rw [heq, habs_eq]
    ring
  have h_int_sq : IntervalIntegrable (fun y => (|f y| - t * |g y|) ^ 2) volume 0 L :=
    (hf_sq.add ((hfg.const_mul (-(2 * t))).add (hg_sq.const_mul (t ^ 2)))).congr
      (fun y _ => (h_integrand_eq y).symm)
  have h_nn : (0 : ℝ) ≤ ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg (|f u| - t * |g u|))
  have h_val : ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 =
      A - 2 * t * B + t ^ 2 * C := by
    have hcongr : ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 =
        ∫ y in (0 : ℝ)..L,
          (f y ^ 2 + (-(2 * t) * |f y * g y| + t ^ 2 * g y ^ 2)) :=
      intervalIntegral.integral_congr (fun y _ => h_integrand_eq y)
    rw [hcongr, intervalIntegral.integral_add hf_sq
      ((hfg.const_mul (-(2 * t))).add (hg_sq.const_mul (t ^ 2))),
      intervalIntegral.integral_add (hfg.const_mul (-(2 * t))) (hg_sq.const_mul (t ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  linarith
/-- Cauchy-Schwarz for interval integrals in square-root form. -/
theorem integral_abs_mul_le_sqrt
    {L : ℝ} (hL : 0 < L)
    {f g : ℝ → ℝ}
    (hf_sq : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hg_sq : IntervalIntegrable (fun y => g y ^ 2) volume 0 L)
    (hfg : IntervalIntegrable (fun y => |f y * g y|) volume 0 L) :
    ∫ y in (0 : ℝ)..L, |f y * g y| ≤
      sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
        sqrt (∫ y in (0 : ℝ)..L, g y ^ 2) := by
  set B := ∫ y in (0 : ℝ)..L, |f y * g y|
  set R := sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
    sqrt (∫ y in (0 : ℝ)..L, g y ^ 2)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hL.le (fun u _ => abs_nonneg _)
  have hR_nn : 0 ≤ R := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hsq := sq_integral_abs_mul_le hL hf_sq hg_sq hfg
  have hR_sq : R ^ 2 =
      (∫ y in (0 : ℝ)..L, f y ^ 2) * (∫ y in (0 : ℝ)..L, g y ^ 2) := by
    simp only [R, mul_pow,
      sq_sqrt (intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _))]
  have : B ^ 2 ≤ R ^ 2 := by linarith
  exact le_of_sq_le_sq this hR_nn
/-- Agmon's inequality with only right derivatives on the open interval.

This is the version compatible with zero-extended interval-domain lifts: the
endpoints need not have full `HasDerivAt` data.  The proof is the same as
`agmon_inequality_interval`, using Mathlib's FTC variant for functions
continuous on the closed interval and right-differentiable on the interior. -/
theorem agmon_inequality_interval_rightDeriv
    {L : ℝ} (hL : 0 < L)
    {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 L))
    (hf_deriv : ∀ x ∈ Ioo (0 : ℝ) L, HasDerivWithinAt f (f' x) (Ioi x) x)
    (_hf'_int : IntervalIntegrable f' volume 0 L)
    (hf_sq_int : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hf'_sq_int : IntervalIntegrable (fun y => f' y ^ 2) volume 0 L)
    (hff'_int : IntervalIntegrable (fun y => f y * f' y) volume 0 L)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    f x ^ 2 ≤ (2 / L) * (∫ y in (0 : ℝ)..L, f y ^ 2) +
      2 * sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
        sqrt (∫ y in (0 : ℝ)..L, f' y ^ 2) := by
  set If2 := ∫ y in (0 : ℝ)..L, f y ^ 2 with hIf2_def
  set If'2 := ∫ y in (0 : ℝ)..L, f' y ^ 2 with hIf'2_def
  have hIf2_nn : 0 ≤ If2 := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  have hfsq_deriv : ∀ s ∈ Ioo (0 : ℝ) L,
      HasDerivWithinAt (fun t => f t ^ 2) (2 * f s * f' s) (Ioi s) s := by
    intro s hs
    have h := HasDerivWithinAt.fun_pow (hf_deriv s hs) 2
    simp only [Nat.cast_ofNat] at h
    convert h using 1 <;> (try rfl)
    ring
  have hfsq_cont : ContinuousOn (fun t => f t ^ 2) (Icc (0 : ℝ) L) := by
    have hmul : ContinuousOn (fun t => f t * f t) (Icc (0 : ℝ) L) :=
      hf_cont.mul hf_cont
    refine hmul.congr ?_
    intro t ht
    ring
  have h2ff'_int : IntervalIntegrable (fun s => 2 * f s * f' s) volume 0 L :=
    (hff'_int.const_mul 2).congr (fun s _ => by ring)
  have habs_ff' : IntervalIntegrable (fun y => |f y * f' y|) volume 0 L := by
    have := hff'_int.norm
    simp only [Real.norm_eq_abs] at this
    exact this
  have hftc : ∀ y₀ ∈ Icc (0 : ℝ) L,
      ∫ s in y₀..x, (2 * f s * f' s) = f x ^ 2 - f y₀ ^ 2 := by
    intro y₀ hy₀
    have hsub : uIcc y₀ x ⊆ Icc 0 L := uIcc_subset_Icc hy₀ hx
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hcont := hfsq_cont.mono hsub)
      (hderiv := by
        intro s hs
        have hs_uIoo : s ∈ uIoo y₀ x := by
          simpa [Ioo_min_max] using hs
        exact hfsq_deriv s (uIoo_subset_Ioo hy₀ hx hs_uIoo))
      (hint := h2ff'_int.mono
        (uIcc_subset_uIcc (Icc_subset_uIcc hy₀) (Icc_subset_uIcc hx))
        le_rfl)
  set Iff' := ∫ y in (0 : ℝ)..L, |f y * f' y|
  have hpointwise : ∀ y₀ ∈ Icc (0 : ℝ) L, f x ^ 2 ≤ f y₀ ^ 2 + 2 * Iff' := by
    intro y₀ hy₀
    have hftc_eq := hftc y₀ hy₀
    try simp only at hftc_eq
    have : f x ^ 2 = f y₀ ^ 2 + ∫ s in y₀..x, (2 * f s * f' s) := by
      linarith
    rw [this]
    suffices ∫ s in y₀..x, (2 * f s * f' s) ≤ 2 * Iff' by linarith
    calc ∫ s in y₀..x, (2 * f s * f' s)
        ≤ |∫ s in y₀..x, (2 * f s * f' s)| := le_abs_self _
      _ ≤ 2 * Iff' := by
        have habs_eq : (fun s => |2 * f s * f' s|) = fun s => 2 * |f s * f' s| := by
          funext s
          rw [show (2 : ℝ) * f s * f' s = 2 * (f s * f' s) from by ring,
            abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        have h_full_eq : ∫ s in (0 : ℝ)..L, |2 * f s * f' s| = 2 * Iff' := by
          simp_rw [habs_eq]
          exact intervalIntegral.integral_const_mul 2 _
        have h_abs_int : IntervalIntegrable (fun s => |2 * f s * f' s|) volume 0 L := by
          simp_rw [habs_eq]
          exact habs_ff'.const_mul 2
        rcases le_or_gt y₀ x with hle | hgt
        · calc |∫ s in y₀..x, (2 * f s * f' s)|
              ≤ ∫ s in y₀..x, |2 * f s * f' s| :=
                intervalIntegral.abs_integral_le_integral_abs hle
            _ ≤ ∫ s in (0 : ℝ)..L, |2 * f s * f' s| :=
                intervalIntegral.integral_mono_interval hy₀.1 hle hx.2
                  (Filter.Eventually.of_forall fun _ => abs_nonneg _) h_abs_int
            _ = 2 * Iff' := h_full_eq
        · rw [intervalIntegral.integral_symm, abs_neg]
          calc |∫ s in x..y₀, (2 * f s * f' s)|
              ≤ ∫ s in x..y₀, |2 * f s * f' s| :=
                intervalIntegral.abs_integral_le_integral_abs hgt.le
            _ ≤ ∫ s in (0 : ℝ)..L, |2 * f s * f' s| :=
                intervalIntegral.integral_mono_interval hx.1 hgt.le hy₀.2
                  (Filter.Eventually.of_forall fun _ => abs_nonneg _) h_abs_int
            _ = 2 * Iff' := h_full_eq
  have havg : L * f x ^ 2 ≤ If2 + L * (2 * Iff') := by
    have hint_le : ∫ _ in (0 : ℝ)..L, f x ^ 2 ≤
        ∫ y in (0 : ℝ)..L, (f y ^ 2 + 2 * Iff') :=
      intervalIntegral.integral_mono_on hL.le intervalIntegrable_const
        (hf_sq_int.add intervalIntegrable_const) (fun y hy => hpointwise y hy)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hint_le
    rw [intervalIntegral.integral_add hf_sq_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hint_le
    linarith
  have hcs : Iff' ≤ sqrt If2 * sqrt If'2 :=
    integral_abs_mul_le_sqrt hL hf_sq_int hf'_sq_int habs_ff'
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hL]
  nlinarith [hcs]
end Chemotaxis.GagliardoNirenberg
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2 Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.IntervalDomainExistence
/-- Helper: `intervalDomainSupNorm` is nonneg.  When BddAbove holds, it's the
sup of nonneg values ≥ 0.  When NOT BddAbove, it equals 0 by definition. -/
lemma intervalDomainSupNorm_nonneg (f : intervalDomainPoint → ℝ) :
    0 ≤ intervalDomainSupNorm f := by
  unfold intervalDomainSupNorm
  by_cases hbdd : BddAbove (Set.range (fun x : intervalDomainPoint => |f x|))
  · exact le_csSup_of_le hbdd ⟨⟨0, le_refl 0, zero_le_one⟩, rfl⟩ (abs_nonneg _)
  · show 0 ≤ sSup (Set.range fun x => |f x|)
    rw [Real.sSup_def, dif_neg (by simp [hbdd])]
end Chemotaxis.IntervalDomainExistence
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMoserClosure
/-- The concrete interval-domain terminal estimate: pointwise control of
`|u|^p` at one positive exponent controls the interval-domain sup norm. -/
theorem intervalDomain_supNorm_le_of_pointwise_power_control
    {v : intervalDomain.Point → ℝ} {pExp R : ℝ}
    (hp : 0 < pExp) (hR : 0 ≤ R)
    (hpoint : ∀ x : intervalDomain.Point, |v x| ^ pExp ≤ R ^ pExp) :
    intervalDomain.supNorm v ≤ R := by
  change intervalDomainSupNorm v ≤ R
  unfold intervalDomainSupNorm
  apply Real.sSup_le
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    exact (Real.rpow_le_rpow_iff (abs_nonneg (v x)) hR hp).mp (hpoint x)
  · exact hR
end Chemotaxis.Paper2.IntervalDomainMoserClosure
end
end

section
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
/-- Strict positivity of the zero-extension on the closed physical interval. -/
theorem intervalDomainLift_pos_on_Icc
    {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift f y := by
  intro y hy
  simpa [intervalDomainLift, hy] using hf_pos ⟨y, hy⟩
/-- Nonvanishing form of `intervalDomainLift_pos_on_Icc`, for real-power APIs. -/
theorem intervalDomainLift_ne_on_Icc
    {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift f y ≠ 0 := by
  intro y hy
  exact ne_of_gt (intervalDomainLift_pos_on_Icc hf_pos y hy)
/-- Closed-interval continuity of positive real powers of a C² interval-domain lift. -/
theorem intervalDomainLift_rpow_continuousOn_Icc
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun y => (intervalDomainLift f y) ^ (q / 2)) (Set.Icc (0 : ℝ) 1) :=
  hfC2.continuousOn.rpow_const
    (fun y hy => Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hy))
/-- Interior right-derivative chain rule for `g = (intervalDomainLift f)^(q/2)`. -/
theorem intervalDomainLift_rpow_hasDerivWithinAt_Ioi
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt
        (fun z => (intervalDomainLift f z) ^ (q / 2))
        ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
          deriv (intervalDomainLift f) y)
        (Set.Ioi y) y := by
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  have hdiffOn :
      DifferentiableOn ℝ (intervalDomainLift f) (Set.Ioo (0 : ℝ) 1) :=
    (hfC2.differentiableOn (by norm_num)).mono Set.Ioo_subset_Icc_self
  have hdiffAt : DifferentiableAt ℝ (intervalDomainLift f) y :=
    hdiffOn.differentiableAt (isOpen_Ioo.mem_nhds hy)
  have hbase :
      HasDerivAt (intervalDomainLift f) (deriv (intervalDomainLift f) y) y :=
    hdiffAt.hasDerivAt
  have hpow := hbase.rpow_const (p := q / 2)
    (Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hyIcc))
  have hwithin := hpow.hasDerivWithinAt (s := Set.Ioi y)
  convert hwithin using 1 <;> (try rfl)
  ring
/-- Real-power half exponent squares back to the original exponent. -/
theorem rpow_half_sq_of_nonneg {a q : ℝ} (ha : 0 ≤ a) :
    (a ^ (q / 2)) ^ 2 = a ^ q := by
  rw [← Real.rpow_mul_natCast ha (q / 2) 2]
  ring_nf
/-- Squared chain-rule factor for `d(a^(q/2))`. -/
theorem rpow_half_deriv_sq_factor {a b q : ℝ} (ha : 0 ≤ a) :
    ((q / 2) * a ^ (q / 2 - 1) * b) ^ 2 =
      (q ^ 2 / 4) * (a ^ (q - 2) * b ^ 2) := by
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast ha (q / 2 - 1) 2]
  ring_nf
/-- Rewrite a subtype power integral as the corresponding lift power integral. -/
theorem intervalDomain_integral_rpow_eq_lift_integral
    {q : ℝ} {f : intervalDomain.Point → ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q := by
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y) =
    ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  simp [intervalDomainLift, hyIcc]
/-- The `g²` integral for `g = (intervalDomainLift f)^(q/2)` is the subtype
`f^q` integral. -/
theorem intervalDomainLift_rpow_half_sq_integral_eq
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    (∫ y in (0 : ℝ)..1, ((intervalDomainLift f y) ^ (q / 2)) ^ 2) =
      intervalDomain.integral (fun x => f x ^ q) := by
  rw [intervalDomain_integral_rpow_eq_lift_integral (q := q) (f := f)]
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  exact rpow_half_sq_of_nonneg (intervalDomainLift_pos_on_Icc hf_pos y hyIcc).le
/-- Integrability of the `g²` term for
`g = (intervalDomainLift f)^(q/2)`. -/
theorem intervalDomainLift_rpow_half_sq_intervalIntegrable
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (fun y => ((intervalDomainLift f y) ^ (q / 2)) ^ 2) volume (0 : ℝ) 1 :=
  (((intervalDomainLift_rpow_continuousOn_Icc (q := q) hf_pos hfC2).pow 2).mono
    (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).intervalIntegrable
/-- Integrability of the `g'²` term for
`g = (intervalDomainLift f)^(q/2)`, using the ordinary derivative representative
on the open interval. -/
theorem intervalDomainLift_rpow_deriv_sq_intervalIntegrable
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (fun y =>
        ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
          deriv (intervalDomainLift f) y) ^ 2)
      volume (0 : ℝ) 1 := by
  set raw : ℝ → ℝ := fun y =>
    ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
      deriv (intervalDomainLift f) y) ^ 2
  set rep : ℝ → ℝ := fun y =>
    ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y) ^ 2
  have hrep_cont : ContinuousOn rep (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hpow : ContinuousOn
        (fun y => (intervalDomainLift f y) ^ (q / 2 - 1)) (Set.Icc (0 : ℝ) 1) :=
      hfC2.continuousOn.rpow_const
        (fun y hy => Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hy))
    have hdw : ContinuousOn
        (derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_derivWithin_of_contDiffOn_two hfC2
    exact (((continuousOn_const.mul hpow).mul hdw).pow 2)
  have hrep_int : IntervalIntegrable rep volume 0 1 := hrep_cont.intervalIntegrable
  change IntervalIntegrable raw volume (0 : ℝ) 1
  refine hrep_int.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
  apply hne
  have hderiv_eq :
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y =
        deriv (intervalDomainLift f) y :=
    (deriv_eq_derivWithin_interior hyIoo).symm
  simp only [raw, rep, hderiv_eq]
/-- Integrability of the derivative representative for
`g = (intervalDomainLift f)^(q/2)`. -/
theorem intervalDomainLift_rpow_deriv_intervalIntegrable
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (fun y =>
        (q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
          deriv (intervalDomainLift f) y)
      volume (0 : ℝ) 1 := by
  set raw : ℝ → ℝ := fun y =>
    (q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
      deriv (intervalDomainLift f) y
  set rep : ℝ → ℝ := fun y =>
    (q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y
  have hrep_cont : ContinuousOn rep (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hpow : ContinuousOn
        (fun y => (intervalDomainLift f y) ^ (q / 2 - 1)) (Set.Icc (0 : ℝ) 1) :=
      hfC2.continuousOn.rpow_const
        (fun y hy => Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hy))
    have hdw : ContinuousOn
        (derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_derivWithin_of_contDiffOn_two hfC2
    exact (continuousOn_const.mul hpow).mul hdw
  have hrep_int : IntervalIntegrable rep volume 0 1 := hrep_cont.intervalIntegrable
  change IntervalIntegrable raw volume (0 : ℝ) 1
  refine hrep_int.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
  apply hne
  have hderiv_eq :
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y =
        deriv (intervalDomainLift f) y :=
    (deriv_eq_derivWithin_interior hyIoo).symm
  simp only [raw, rep, hderiv_eq]
/-- The `g'²` integral for `g = (intervalDomainLift f)^(q/2)` is the expected
constant multiple of the interval-domain gradient integral. -/
theorem intervalDomainLift_rpow_deriv_sq_integral_eq
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    (∫ y in (0 : ℝ)..1,
        ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
          deriv (intervalDomainLift f) y) ^ 2) =
      (q ^ 2 / 4) * intervalDomain.integral
        (fun x => f x ^ (q - 2) * (intervalDomain.gradNorm f x) ^ 2) := by
  change (∫ y in (0 : ℝ)..1,
        ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
          deriv (intervalDomainLift f) y) ^ 2) =
      (q ^ 2 / 4) *
        (∫ y in (0 : ℝ)..1,
          intervalDomainLift
            (fun x : intervalDomain.Point =>
              f x ^ (q - 2) * (intervalDomain.gradNorm f x) ^ 2) y)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  have hchain := rpow_half_deriv_sq_factor
    (a := intervalDomainLift f y) (b := deriv (intervalDomainLift f) y) (q := q)
    (intervalDomainLift_pos_on_Icc hf_pos y hyIcc).le
  have hlift :
      intervalDomainLift
          (fun x : intervalDomain.Point =>
            f x ^ (q - 2) * (intervalDomain.gradNorm f x) ^ 2) y =
        (intervalDomainLift f y) ^ (q - 2) *
          (deriv (intervalDomainLift f) y) ^ 2 := by
    simp [intervalDomainLift, intervalDomain, intervalDomainGradNorm, hyIcc, sq_abs]
  change ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
        deriv (intervalDomainLift f) y) ^ 2 =
      (q ^ 2 / 4) *
        intervalDomainLift
          (fun x : intervalDomain.Point =>
            f x ^ (q - 2) * (intervalDomain.gradNorm f x) ^ 2) y
  rw [hchain, hlift]
/-- Integrability of the `g * g'` term for
`g = (intervalDomainLift f)^(q/2)`. -/
theorem intervalDomainLift_rpow_deriv_product_intervalIntegrable
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (fun y =>
        (intervalDomainLift f y) ^ (q / 2) *
          ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
            deriv (intervalDomainLift f) y))
      volume (0 : ℝ) 1 := by
  set raw : ℝ → ℝ := fun y =>
    (intervalDomainLift f y) ^ (q / 2) *
      ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
        deriv (intervalDomainLift f) y)
  set rep : ℝ → ℝ := fun y =>
    (intervalDomainLift f y) ^ (q / 2) *
      ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
        derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y)
  have hrep_cont : ContinuousOn rep (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hpow0 : ContinuousOn
        (fun y => (intervalDomainLift f y) ^ (q / 2)) (Set.Icc (0 : ℝ) 1) :=
      intervalDomainLift_rpow_continuousOn_Icc (q := q) hf_pos hfC2
    have hpow1 : ContinuousOn
        (fun y => (intervalDomainLift f y) ^ (q / 2 - 1)) (Set.Icc (0 : ℝ) 1) :=
      hfC2.continuousOn.rpow_const
        (fun y hy => Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hy))
    have hdw : ContinuousOn
        (derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_derivWithin_of_contDiffOn_two hfC2
    exact hpow0.mul ((continuousOn_const.mul hpow1).mul hdw)
  have hrep_int : IntervalIntegrable rep volume 0 1 := hrep_cont.intervalIntegrable
  change IntervalIntegrable raw volume (0 : ℝ) 1
  refine hrep_int.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
  apply hne
  have hderiv_eq :
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y =
      deriv (intervalDomainLift f) y :=
    (deriv_eq_derivWithin_interior hyIoo).symm
  simp only [raw, rep, hderiv_eq]
/-- Endpoint-safe Agmon applied to `g = (intervalDomainLift f)^(q/2)`. -/
theorem intervalDomainLift_rpow_agmon_bound
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (intervalDomainLift f x) ^ q ≤
      2 * intervalDomain.integral (fun z => f z ^ q) +
        2 * Real.sqrt (intervalDomain.integral (fun z => f z ^ q)) *
          Real.sqrt
            ((q ^ 2 / 4) *
              intervalDomain.integral
                (fun z => f z ^ (q - 2) *
                  (intervalDomain.gradNorm f z) ^ 2)) := by
  have hag := Chemotaxis.GagliardoNirenberg.agmon_inequality_interval_rightDeriv
    (L := 1) (by norm_num : (0 : ℝ) < 1)
    (f := fun y => (intervalDomainLift f y) ^ (q / 2))
    (f' := fun y =>
      (q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
        deriv (intervalDomainLift f) y)
    (intervalDomainLift_rpow_continuousOn_Icc (q := q) hf_pos hfC2)
    (intervalDomainLift_rpow_hasDerivWithinAt_Ioi (q := q) hf_pos hfC2)
    (intervalDomainLift_rpow_deriv_intervalIntegrable (q := q) hf_pos hfC2)
    (intervalDomainLift_rpow_half_sq_intervalIntegrable (q := q) hf_pos hfC2)
    (intervalDomainLift_rpow_deriv_sq_intervalIntegrable (q := q) hf_pos hfC2)
    (intervalDomainLift_rpow_deriv_product_intervalIntegrable (q := q) hf_pos hfC2)
    hx
  have hxpow :
      ((intervalDomainLift f x) ^ (q / 2)) ^ 2 =
        (intervalDomainLift f x) ^ q :=
    rpow_half_sq_of_nonneg (intervalDomainLift_pos_on_Icc hf_pos x hx).le
  rw [hxpow,
    intervalDomainLift_rpow_half_sq_integral_eq (q := q) hf_pos,
    intervalDomainLift_rpow_deriv_sq_integral_eq (q := q) hf_pos] at hag
  norm_num at hag
  simpa [mul_assoc] using hag
/-- Nonnegativity of interval-domain positive real-power integrals. -/
theorem intervalDomain_integral_rpow_nonneg
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    0 ≤ intervalDomain.integral (fun x => f x ^ q) := by
  change 0 ≤ ∫ y in (0 : ℝ)..1,
    intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y
  refine intervalIntegral.integral_nonneg (by norm_num) (fun y hy => ?_)
  simp [intervalDomainLift, hy, Real.rpow_nonneg (hf_pos ⟨y, hy⟩).le q]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem power_continuousOn_timeSlice
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun y => (intervalDomainLift (u t) y) ^ q)
      (Set.Icc (0 : ℝ) 1) := by
  have hU := intervalDomain_continuousOn_timeSlice
    hsol.regularity.2.2.2.2.2.2.1 ht
  exact hU.rpow_const (fun y hy => Or.inl (ne_of_gt (by
    let x : intervalDomain.Point := ⟨y, hy⟩
    have hpos : 0 < u t x := u_pos hsol ht.1 ht.2 x
    simpa [intervalDomainLift, hy] using hpos)))
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainMoserClosure
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open scoped Interval
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
theorem intervalDomain_higher_Lp_le_Linf_rpow_mul_seed
    {f : intervalDomain.Point → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_bdd : BddAbove (Set.range fun x : intervalDomain.Point => |f x|))
    {pExp rho : ℝ}
    (hpExp : 0 ≤ pExp) (hrho : 0 ≤ rho)
    (hLeftInt :
      IntervalIntegrable
        (intervalDomainLift (fun x => f x ^ (pExp + rho)))
        MeasureTheory.volume 0 1)
    (hPowInt :
      IntervalIntegrable
        (intervalDomainLift (fun x => f x ^ pExp))
        MeasureTheory.volume 0 1) :
    intervalDomain.integral (fun x => f x ^ (pExp + rho)) ≤
      (intervalDomainSupNorm f) ^ rho *
        intervalDomain.integral (fun x => f x ^ pExp) := by
  change intervalDomainIntegral _ ≤ _ * intervalDomainIntegral _
  unfold intervalDomainIntegral
  set M := intervalDomainSupNorm f
  have hRightInt :
      IntervalIntegrable
        (fun y => M ^ rho * intervalDomainLift (fun x => f x ^ pExp) y)
        MeasureTheory.volume 0 1 :=
    hPowInt.const_mul (M ^ rho)
  have hmono :
      (∫ y in (0 : ℝ)..1,
          intervalDomainLift (fun x => f x ^ (pExp + rho)) y) ≤
        ∫ y in (0 : ℝ)..1,
          M ^ rho * intervalDomainLift (fun x => f x ^ pExp) y := by
    refine intervalIntegral.integral_mono_on zero_le_one hLeftInt hRightInt ?_
    intro y hy
    simp only [intervalDomainLift, hy]
    have hfy : 0 ≤ f ⟨y, hy⟩ := hf_nonneg ⟨y, hy⟩
    have hfM : f ⟨y, hy⟩ ≤ M := by
      have : |f ⟨y, hy⟩| ≤ M :=
        le_csSup hf_bdd ⟨⟨y, hy⟩, rfl⟩
      exact le_trans (le_abs_self _) this
    calc
      f ⟨y, hy⟩ ^ (pExp + rho)
          = f ⟨y, hy⟩ ^ pExp * f ⟨y, hy⟩ ^ rho :=
        Real.rpow_add_of_nonneg hfy hpExp hrho
      _ = f ⟨y, hy⟩ ^ rho * f ⟨y, hy⟩ ^ pExp := mul_comm _ _
      _ ≤ M ^ rho * f ⟨y, hy⟩ ^ pExp :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hfy hfM hrho)
          (Real.rpow_nonneg hfy pExp)
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono
end Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainMoserClosure
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
/-- The endpoint-safe Agmon estimate for a slice of the faithful general-`m`
equation.  Only positivity and spatial regularity are used. -/
theorem intervalDomainM_supNorm_rpow_le_energy_plus_weighted
    {p : CM2Params} {T t P : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hP : 0 < P) :
    intervalDomainSupNorm (u t) ^ P ≤
      2 * intervalDomain.integral (fun x => (u t x) ^ P) +
        2 * Real.sqrt (intervalDomain.integral (fun x => (u t x) ^ P)) *
          Real.sqrt ((P ^ 2 / 4) *
            intervalDomainLpWeightedGradientDissipation P u t) := by
  let C : ℝ :=
    2 * intervalDomain.integral (fun x => (u t x) ^ P) +
      2 * Real.sqrt (intervalDomain.integral (fun x => (u t x) ^ P)) *
        Real.sqrt ((P ^ 2 / 4) *
          intervalDomainLpWeightedGradientDissipation P u t)
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hfpos : ∀ x : intervalDomain.Point, 0 < u t x :=
    fun x => hsol.u_pos_prime ht0 htT
  have hC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hY0 : 0 ≤ intervalDomain.integral (fun x => (u t x) ^ P) :=
    intervalDomain_integral_rpow_nonneg hfpos
  have hG0 : 0 ≤ intervalDomainLpWeightedGradientDissipation P u t := by
    unfold intervalDomainLpWeightedGradientDissipation intervalDomain
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx => by
      simp only [intervalDomainLift, hx, dif_pos]
      exact mul_nonneg (Real.rpow_nonneg (hfpos ⟨x, hx⟩).le _)
        (sq_nonneg _))
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (mul_nonneg (by norm_num) hY0)
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  have hpointPow : ∀ x : intervalDomain.Point, (u t x) ^ P ≤ C := by
    intro x
    have hag := intervalDomainLift_rpow_agmon_bound
      (q := P) hfpos hC2 x.2
    have hlift : intervalDomainLift (u t) x.1 = u t x :=
      intervalDomainLift_coe_apply (u t) x
    rw [hlift] at hag
    simpa [C, intervalDomainLpWeightedGradientDissipation] using hag
  let R : ℝ := C ^ P⁻¹
  have hR0 : 0 ≤ R := Real.rpow_nonneg hC0 _
  have hRpow : R ^ P = C := by
    dsimp [R]
    exact Real.rpow_inv_rpow hC0 hP.ne'
  have hpoint : ∀ x : intervalDomain.Point, |u t x| ^ P ≤ R ^ P := by
    intro x
    rw [hRpow]
    simpa [abs_of_pos (hfpos x)] using hpointPow x
  have hsup : intervalDomainSupNorm (u t) ≤ R :=
    intervalDomain_supNorm_le_of_pointwise_power_control hP hR0 hpoint
  calc
    intervalDomainSupNorm (u t) ^ P ≤ R ^ P :=
      Real.rpow_le_rpow (intervalDomainSupNorm_nonneg (u t)) hsup hP.le
    _ = C := hRpow
end Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap
end
end

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainMoserClosure
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality

theorem solution
    {p : CM2Params} {T rho p0 P C0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hrho : 0 < rho) (hp0 : 0 < p0) (hP : p0 ≤ P)
    (hrho2 : rho < 2 * p0)
    (hseed : ∀ t, 0 < t → t < T →
      intervalDomainM.integral (fun x => (u t x) ^ p0) ≤ C0) :
    ∀ eps > 0, ∀ t, 0 < t → t < T →
      intervalDomain.integral (fun x => (u t x) ^ (P + rho)) ≤
        eps * ((P ^ 2 / 4) *
          intervalDomainLpWeightedGradientDissipation P u t) +
            scalarSeedAgmonAbsorbConstant (max C0 0) P p0 rho eps := by
  intro eps heps
  let M0 : ℝ := max C0 0
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hseedBound : ∀ t, 0 < t → t < T →
      intervalDomain.integral (fun x => (u t x) ^ p0) ≤ M0 := by
    intro t ht0 htT
    exact (hseed t ht0 htT).trans (le_max_left _ _)
  have hPpos : 0 < P := hp0.trans_le hP
  intro t ht0 htT
  let U : ℝ := intervalDomainSupNorm (u t)
  let S : ℝ := U ^ P
  let Y : ℝ := intervalDomain.integral (fun x => (u t x) ^ P)
  let G : ℝ := (P ^ 2 / 4) *
    intervalDomainLpWeightedGradientDissipation P u t
  let seed : ℝ := intervalDomain.integral (fun x => (u t x) ^ p0)
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hfpos : ∀ x : intervalDomain.Point, 0 < u t x :=
    fun x => hsol.u_pos_prime ht0 htT
  have hf0 : ∀ x : intervalDomain.Point, 0 ≤ u t x := fun x => (hfpos x).le
  have hfbdd : BddAbove (range fun x : intervalDomain.Point => |u t x|) :=
    solution_slice_abs_bddAbove hsol ht
  have hpowerLiftCont : ∀ q : ℝ, ContinuousOn
      (intervalDomainLift (fun x : intervalDomain.Point => (u t x) ^ q))
      (Icc (0 : ℝ) 1) := by
    intro q
    refine (power_continuousOn_timeSlice (q := q) hsol ht).congr ?_
    intro y hy
    simp [intervalDomainLift, hy]
  have hseedInt : IntervalIntegrable
      (intervalDomainLift (fun x : intervalDomain.Point => (u t x) ^ p0))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hpowerLiftCont p0
  have hYInt : IntervalIntegrable
      (intervalDomainLift (fun x : intervalDomain.Point => (u t x) ^ P))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hpowerLiftCont P
  have hhighInt : IntervalIntegrable
      (intervalDomainLift (fun x : intervalDomain.Point => (u t x) ^ (P + rho)))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hpowerLiftCont (P + rho)
  have hYleftInt : IntervalIntegrable
      (intervalDomainLift
        (fun x : intervalDomain.Point => (u t x) ^ (p0 + (P - p0))))
      volume 0 1 := by
    simpa [show p0 + (P - p0) = P by ring] using hYInt
  have hhighLeftInt : IntervalIntegrable
      (intervalDomainLift (fun x : intervalDomain.Point =>
        (u t x) ^ (p0 + (P + rho - p0)))) volume 0 1 := by
    simpa [show p0 + (P + rho - p0) = P + rho by ring] using hhighInt
  have hU0 : 0 ≤ U := by dsimp [U]; exact intervalDomainSupNorm_nonneg _
  have hS0 : 0 ≤ S := Real.rpow_nonneg hU0 _
  have hG0 : 0 ≤ G := by
    dsimp [G]
    exact mul_nonneg (by positivity) (by
      unfold intervalDomainLpWeightedGradientDissipation intervalDomain
      exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx => by
        simp only [intervalDomainLift, hx, dif_pos]
        exact mul_nonneg (Real.rpow_nonneg (hfpos ⟨x, hx⟩).le _)
          (sq_nonneg _)))
  have hYraw := intervalDomain_higher_Lp_le_Linf_rpow_mul_seed
    (f := u t) hf0 hfbdd (pExp := p0) (rho := P - p0)
      hp0.le (sub_nonneg.mpr hP) hYleftInt hseedInt
  have hYseed : Y ≤ U ^ (P - p0) * seed := by
    simpa [Y, U, seed, show p0 + (P - p0) = P by ring] using hYraw
  have hUtheta : U ^ (P - p0) = S ^ ((P - p0) / P) := by
    have hmul : P * ((P - p0) / P) = P - p0 := by
      field_simp [hPpos.ne']
    calc
      U ^ (P - p0) = U ^ (P * ((P - p0) / P)) := by rw [hmul]
      _ = (U ^ P) ^ ((P - p0) / P) := by rw [Real.rpow_mul hU0]
      _ = S ^ ((P - p0) / P) := rfl
  have hYle : Y ≤ M0 * S ^ ((P - p0) / P) := by
    calc
      Y ≤ U ^ (P - p0) * seed := hYseed
      _ ≤ U ^ (P - p0) * M0 :=
        mul_le_mul_of_nonneg_left (hseedBound t ht0 htT)
          (Real.rpow_nonneg hU0 _)
      _ = M0 * S ^ ((P - p0) / P) := by rw [hUtheta]; ring
  have hsup : S ≤ 2 * Y + 2 * Real.sqrt Y * Real.sqrt G := by
    simpa [S, U, Y, G] using
      intervalDomainM_supNorm_rpow_le_energy_plus_weighted hsol ht0 htT hPpos
  have hSineq : S ≤
      2 * M0 * S ^ ((P - p0) / P) +
        2 * Real.sqrt (M0 * S ^ ((P - p0) / P)) * Real.sqrt G := by
    calc
      S ≤ 2 * Y + 2 * Real.sqrt Y * Real.sqrt G := hsup
      _ ≤ 2 * (M0 * S ^ ((P - p0) / P)) +
          2 * Real.sqrt (M0 * S ^ ((P - p0) / P)) * Real.sqrt G := by
        have hsqrt := Real.sqrt_le_sqrt hYle
        have hsqrtMul := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg G)
        nlinarith
      _ = _ := by ring
  have hhighRaw := intervalDomain_higher_Lp_le_Linf_rpow_mul_seed
    (f := u t) hf0 hfbdd (pExp := p0) (rho := P + rho - p0)
      hp0.le (by linarith) hhighLeftInt hseedInt
  have hhighSeed : intervalDomain.integral (fun x => (u t x) ^ (P + rho)) ≤
      U ^ (P + rho - p0) * seed := by
    simpa [U, seed, show p0 + (P + rho - p0) = P + rho by ring] using hhighRaw
  have hUalpha : U ^ (P + rho - p0) =
      S ^ ((P + rho - p0) / P) := by
    have hmul : P * ((P + rho - p0) / P) = P + rho - p0 := by
      field_simp [hPpos.ne']
    calc
      U ^ (P + rho - p0) = U ^ (P * ((P + rho - p0) / P)) := by rw [hmul]
      _ = (U ^ P) ^ ((P + rho - p0) / P) := by rw [Real.rpow_mul hU0]
      _ = S ^ ((P + rho - p0) / P) := rfl
  have hhighLe : intervalDomain.integral (fun x => (u t x) ^ (P + rho)) ≤
      M0 * S ^ ((P + rho - p0) / P) := by
    calc
      _ ≤ U ^ (P + rho - p0) * seed := hhighSeed
      _ ≤ U ^ (P + rho - p0) * M0 :=
        mul_le_mul_of_nonneg_left (hseedBound t ht0 htT)
          (Real.rpow_nonneg hU0 _)
      _ = M0 * S ^ ((P + rho - p0) / P) := by rw [hUalpha]; ring
  exact hhighLe.trans (scalar_seed_agmon_absorb hM0 hS0 hG0
    hp0 hP hrho hrho2 heps hSineq)
