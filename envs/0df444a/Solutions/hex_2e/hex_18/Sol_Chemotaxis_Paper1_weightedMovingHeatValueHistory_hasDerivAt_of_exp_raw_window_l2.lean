-- Prove2me | solution 1 for Chemotaxis.Paper1.weightedMovingHeatValueHistory_hasDerivAt_of_exp_raw_window_l2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:43:54.835003+00:00
-- url     : https://prove2.me/submissions/d77415cc-8b10-49a1-b10b-51d73dc9e004

import Definitions.hex_26.hex_4c.Def_Chemotaxis_Paper1_WholeLineCauchySemigroupRestart
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_18.hex_60.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradientCandidate
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real
open scoped ENNReal
noncomputable section
/-- Power-integral form of the heat-kernel `L^p` norm. -/
theorem heatKernel_Lp_power_integral_eq {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ∫ x : ℝ, |heatKernel t x| ^ p =
      (1 / Real.sqrt (4 * Real.pi * t)) ^ p *
        Real.sqrt (Real.pi / (p / (4 * t))) := by
  have hcoeff_nonneg : 0 ≤ 1 / Real.sqrt (4 * Real.pi * t) := by
    positivity
  have hb : 0 < p / (4 * t) := by
    positivity
  unfold heatKernel
  rw [show
      (fun x : ℝ =>
          |1 / Real.sqrt (4 * Real.pi * t) *
              Real.exp (-x ^ 2 / (4 * t))| ^ p) =
        fun x : ℝ =>
          (1 / Real.sqrt (4 * Real.pi * t)) ^ p *
            Real.exp (-(p / (4 * t)) * x ^ 2) by
      ext x
      rw [abs_mul, abs_of_nonneg hcoeff_nonneg,
        abs_of_nonneg (Real.exp_nonneg _)]
      rw [Real.mul_rpow hcoeff_nonneg (Real.exp_nonneg _)]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      field_simp [ne_of_gt ht]]
  rw [MeasureTheory.integral_const_mul, integral_gaussian (p / (4 * t))]
/-- Closed-form finite `L^p` norm of the heat kernel on `ℝ`. -/
theorem heatKernel_Lp_norm_eq {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    (∫ x : ℝ, |heatKernel t x| ^ p) ^ (1 / p) =
      heatKernelLpNormClosedForm t p := by
  rw [heatKernel_Lp_power_integral_eq ht hp]
  rfl
theorem heatKernel_Lp_norm_eq_norm {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    (∫ x : ℝ, ‖heatKernel t x‖ ^ p) ^ (1 / p) =
      heatKernelLpNormClosedForm t p := by
  simpa [Real.norm_eq_abs] using heatKernel_Lp_norm_eq ht hp
theorem heatKernel_translated_Lp_norm_eq {t p : ℝ} (ht : 0 < t)
    (hp : 0 < p) (x : ℝ) :
    (∫ y : ℝ, ‖heatKernel t (x - y)‖ ^ p) ^ (1 / p) =
      heatKernelLpNormClosedForm t p := by
  have hkey :
      (fun y : ℝ => ‖heatKernel t (x - y)‖ ^ p) =
        fun y : ℝ => (fun z : ℝ => ‖heatKernel t z‖ ^ p) (y + (-x)) := by
    ext y
    rw [show x - y = -(y + (-x)) by ring, heatKernel_neg]
  rw [hkey]
  have hshift :
      ∫ y : ℝ, (fun z : ℝ => ‖heatKernel t z‖ ^ p) (y + (-x)) =
        ∫ z : ℝ, ‖heatKernel t z‖ ^ p := by
    simpa using
      (integral_add_right_eq_self
        (fun z : ℝ => ‖heatKernel t z‖ ^ p) (-x))
  rw [hshift]
  exact heatKernel_Lp_norm_eq_norm ht hp
end
end Chemotaxis.PDE
end

section
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real
open scoped ENNReal
noncomputable section
open Chemotaxis.IntervalDomain
/-- Hölder endpoint of the heat-semigroup smoothing estimate. -/
theorem heatSemigroup_Lp_Linfty_smoothing_abs
    {f : ℝ → ℝ} {t p r : ℝ} (ht : 0 < t)
    (hrp : r.HolderConjugate p) (x : ℝ)
    (hf_mem : MeasureTheory.MemLp f (ENNReal.ofReal p) MeasureTheory.volume) :
    |heatSemigroup t f x| ≤
      heatKernelLpNormClosedForm t r *
        (∫ y : ℝ, ‖f y‖ ^ p) ^ (1 / p) := by
  have hkernel_mem :
      MeasureTheory.MemLp (fun y : ℝ => heatKernel t (x - y))
        (ENNReal.ofReal r) MeasureTheory.volume :=
    heatKernel_translated_memLp ht hrp.pos x
  have hholder :
      ∫ y : ℝ, ‖heatKernel t (x - y)‖ * ‖f y‖ ≤
        (∫ y : ℝ, ‖heatKernel t (x - y)‖ ^ r) ^ (1 / r) *
          (∫ y : ℝ, ‖f y‖ ^ p) ^ (1 / p) :=
    MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      (μ := MeasureTheory.volume)
      (f := fun y : ℝ => heatKernel t (x - y)) (g := f)
      hrp hkernel_mem hf_mem
  unfold heatSemigroup
  calc
    |∫ y : ℝ, heatKernel t (x - y) * f y|
        = ‖∫ y : ℝ, heatKernel t (x - y) * f y‖ := by
          rw [Real.norm_eq_abs]
    _ ≤ ∫ y : ℝ, ‖heatKernel t (x - y) * f y‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y : ℝ, ‖heatKernel t (x - y)‖ * ‖f y‖ := by
        congr 1
        ext y
        rw [norm_mul]
    _ ≤ (∫ y : ℝ, ‖heatKernel t (x - y)‖ ^ r) ^ (1 / r) *
          (∫ y : ℝ, ‖f y‖ ^ p) ^ (1 / p) :=
        hholder
    _ = heatKernelLpNormClosedForm t r *
          (∫ y : ℝ, ‖f y‖ ^ p) ^ (1 / p) := by
        rw [heatKernel_translated_Lp_norm_eq ht hrp.pos x]
end
end Chemotaxis.PDE
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeat_conjugation_kernel_identity
    {t : ℝ} (ht : 0 < t) (eta c x y : ℝ) :
    Real.exp (eta * x) * heatKernel t (x + c * t - y) =
      weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          Real.exp (eta * y)) := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hexponent :
      eta * x + -(x + c * t - y) ^ 2 / (4 * t) =
        (eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) + eta * y) := by
    field_simp [ht0]
    ring
  unfold weightedMovingHeatGrowth weightedMovingHeatMarkovKernel heatKernel
  calc
    Real.exp (eta * x) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + c * t - y) ^ 2 / (4 * t))) =
        (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp
            (eta * x + -(x + c * t - y) ^ 2 / (4 * t)) := by
      rw [Real.exp_add]
      ring
    _ = (1 / Real.sqrt (4 * Real.pi * t)) *
        Real.exp ((eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) +
            eta * y)) := by rw [hexponent]
    _ = Real.exp ((eta ^ 2 - c * eta) * t) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t)) *
            Real.exp (eta * y)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Exponentially conjugating the moving modified heat semigroup gives the
weighted moving heat operator, including the semigroup damping factor. -/
theorem exp_mul_movingFrameHeatOp_eq_weightedMovingHeatEta
    {eta c t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    Real.exp (eta * x) *
        movingFrameHeatOp c t f x =
      Real.exp (-t) *
        weightedMovingHeatEta eta c t
          (fun y => Real.exp (eta * y) * f y) x := by
  unfold movingFrameHeatOp wholeLineCauchyHeatOp
    modifiedSemigroup heatSemigroup
    weightedMovingHeatEta
  rw [show Real.exp (eta * x) *
      (Real.exp (-t) *
        ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) =
      Real.exp (-t) *
        (Real.exp (eta * x) *
          ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) by ring]
  congr 1
  conv_lhs => rw [← integral_const_mul]
  conv_rhs => rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hk := weightedMovingHeat_conjugation_kernel_identity ht eta c x y
  calc
    Real.exp (eta * x) * (heatKernel t (x + c * t - y) * f y) =
        (Real.exp (eta * x) * heatKernel t (x + c * t - y)) * f y := by
          ring
    _ = (weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          Real.exp (eta * y))) * f y := by rw [hk]
    _ = weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          (Real.exp (eta * y) * f y)) := by ring
/-- Kernel-level derivative conjugation.  This is the differentiated form of
`weightedMovingHeat_conjugation_kernel_identity`, written without invoking a
two-variable chain rule. -/
theorem weightedMovingHeatGradient_conjugation_kernel_identity
    {t : ℝ} (ht : 0 < t) (eta c x y : ℝ) :
    Real.exp (eta * x) *
        deriv (fun z : ℝ => heatKernel t (z - y)) (x + c * t) =
      weightedMovingHeatGrowth eta c t *
        ((deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * eta) * t - y) * Real.exp (eta * y)) -
          eta *
            (weightedMovingHeatMarkovKernel eta c t x y *
              Real.exp (eta * y))) := by
  have htne : t ≠ 0 := ne_of_gt ht
  rw [deriv_heatKernel_translated_left ht,
    deriv_heatKernel ht]
  have hkernel :=
    weightedMovingHeat_conjugation_kernel_identity ht eta c x y
  rw [show heatKernel t (x + c * t - y) =
      heatKernel t ((x + c * t) - y) by ring] at hkernel
  calc
    Real.exp (eta * x) *
        (-(((x + c * t) - y) / (2 * t)) *
          heatKernel t ((x + c * t) - y)) =
      -(((x + c * t) - y) / (2 * t)) *
        (Real.exp (eta * x) * heatKernel t (x + c * t - y)) := by
          ring
    _ = -(((x + c * t) - y) / (2 * t)) *
        (weightedMovingHeatGrowth eta c t *
          (weightedMovingHeatMarkovKernel eta c t x y *
            Real.exp (eta * y))) := by rw [hkernel]
    _ = weightedMovingHeatGrowth eta c t *
        ((-((x + (c - 2 * eta) * t - y) / (2 * t)) *
              heatKernel t (x + (c - 2 * eta) * t - y) *
              Real.exp (eta * y)) -
          eta *
            (weightedMovingHeatMarkovKernel eta c t x y *
              Real.exp (eta * y))) := by
          have hcoef :
              -(((x + c * t) - y) / (2 * t)) =
                -((x + (c - 2 * eta) * t - y) / (2 * t)) - eta := by
            field_simp [htne]
            ring
          unfold weightedMovingHeatMarkovKernel
          rw [hcoef]
          ring
/-- The kernel-gradient analogue of
`exp_mul_movingFrameHeatOp_eq_weightedMovingHeatEta`.  The derivative of the
exponential conjugation contributes the indispensable `-eta` term. -/
theorem exp_mul_movingFrameHeatGradOp_eq_weightedMovingHeatGradientEta_sub
    {eta c t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ)
    (hgrad_int : Integrable (fun y : ℝ =>
      deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y) *
        (Real.exp (eta * y) * f y)))
    (hheat_int : Integrable (fun y : ℝ =>
      weightedMovingHeatMarkovKernel eta c t x y *
        (Real.exp (eta * y) * f y))) :
    Real.exp (eta * x) *
        movingFrameHeatGradOp c t f x =
      Real.exp (-t) *
        (weightedMovingHeatGradientEta eta c t
            (fun y => Real.exp (eta * y) * f y) x -
          eta * weightedMovingHeatEta eta c t
            (fun y => Real.exp (eta * y) * f y) x) := by
  unfold movingFrameHeatGradOp wholeLineCauchyHeatGradOp
    weightedMovingHeatGradientEta
    weightedMovingHeatEta
  rw [← integral_const_mul]
  calc
    (∫ y : ℝ, Real.exp (eta * x) *
        (Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y)) (x + c * t) *
            f y))) =
        ∫ y : ℝ, Real.exp (-t) * weightedMovingHeatGrowth eta c t *
          ((deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * eta) * t - y) *
                (Real.exp (eta * y) * f y)) -
            eta * (weightedMovingHeatMarkovKernel eta c t x y *
              (Real.exp (eta * y) * f y))) := by
          apply integral_congr_ae
          filter_upwards with y
          have hk :=
            weightedMovingHeatGradient_conjugation_kernel_identity
              ht eta c x y
          calc
            Real.exp (eta * x) *
                (Real.exp (-t) *
                  (deriv (fun z : ℝ => heatKernel t (z - y))
                    (x + c * t) * f y)) =
              Real.exp (-t) *
                ((Real.exp (eta * x) *
                  deriv (fun z : ℝ => heatKernel t (z - y))
                    (x + c * t)) * f y) := by ring
            _ = Real.exp (-t) *
                ((weightedMovingHeatGrowth eta c t *
                  ((deriv (fun z : ℝ => heatKernel t z)
                      (x + (c - 2 * eta) * t - y) * Real.exp (eta * y)) -
                    eta * (weightedMovingHeatMarkovKernel eta c t x y *
                      Real.exp (eta * y)))) * f y) := by rw [hk]
            _ = Real.exp (-t) * weightedMovingHeatGrowth eta c t *
                ((deriv (fun z : ℝ => heatKernel t z)
                    (x + (c - 2 * eta) * t - y) *
                      (Real.exp (eta * y) * f y)) -
                  eta * (weightedMovingHeatMarkovKernel eta c t x y *
                    (Real.exp (eta * y) * f y))) := by ring
    _ = Real.exp (-t) * weightedMovingHeatGrowth eta c t *
        (∫ y : ℝ,
          (deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * eta) * t - y) *
                (Real.exp (eta * y) * f y)) -
            eta * (weightedMovingHeatMarkovKernel eta c t x y *
              (Real.exp (eta * y) * f y))) := by
          rw [integral_const_mul]
    _ = Real.exp (-t) * weightedMovingHeatGrowth eta c t *
        ((∫ y : ℝ, deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * eta) * t - y) *
                (Real.exp (eta * y) * f y)) -
          ∫ y : ℝ, eta *
            (weightedMovingHeatMarkovKernel eta c t x y *
              (Real.exp (eta * y) * f y))) := by
          rw [integral_sub hgrad_int (hheat_int.const_mul eta)]
    _ = Real.exp (-t) * weightedMovingHeatGrowth eta c t *
        ((∫ y : ℝ, deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * eta) * t - y) *
                (Real.exp (eta * y) * f y)) -
          eta * (∫ y : ℝ, weightedMovingHeatMarkovKernel eta c t x y *
            (Real.exp (eta * y) * f y))) := by
          rw [integral_const_mul]
    _ = Real.exp (-t) *
        (weightedMovingHeatGrowth eta c t * (
            ∫ y : ℝ, deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * eta) * t - y) *
                (Real.exp (eta * y) * f y)) -
          eta * (weightedMovingHeatGrowth eta c t *
            (∫ y : ℝ, weightedMovingHeatMarkovKernel eta c t x y *
              (Real.exp (eta * y) * f y)))) := by ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Spatial differentiation of the pure-drift heat orbit. -/
theorem wholeLineDriftHeatOp_spatial_hasDerivAt_of_bounded
    {d t x C : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hf_meas : AEStronglyMeasurable f volume)
    (hf : ∀ y, |f y| ≤ C) :
    HasDerivAt (fun z : ℝ => wholeLineDriftHeatOp d t f z)
      (wholeLineDriftHeatGradOp d t f x) x := by
  have hbase := wholeLineCauchyHeatOp_hasDerivAt
    ht hf_meas hf (x := x + d * t)
  have hinner : HasDerivAt (fun z : ℝ => z + d * t) 1 x := by
    simpa using (hasDerivAt_id x).add_const (d * t)
  have hcomp := hbase.comp x hinner
  have hscaled := hcomp.const_mul (Real.exp t)
  simpa [wholeLineDriftHeatOp, wholeLineCauchyMovingHeatOp,
    wholeLineDriftHeatGradOp] using hscaled
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
noncomputable section
namespace Chemotaxis.Paper1
/-- The translated Markov kernels compose with addition of the two positive
times.  The drift translation is additive, so this is exactly the ordinary
Gaussian convolution identity. -/
theorem weightedMovingHeatMarkovKernel_convolution_add
    {eta c r q x z : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (∫ y : ℝ,
        weightedMovingHeatMarkovKernel eta c r x y *
          weightedMovingHeatMarkovKernel eta c q y z) =
      weightedMovingHeatMarkovKernel eta c (r + q) x z := by
  unfold weightedMovingHeatMarkovKernel
  rw [show (fun y : ℝ =>
      heatKernel r (x + (c - 2 * eta) * r - y) *
        heatKernel q (y + (c - 2 * eta) * q - z)) =
      fun y : ℝ =>
        heatKernel r ((x + (c - 2 * eta) * r) - y) *
          heatKernel q (y - (z - (c - 2 * eta) * q)) by
    funext y
    congr 2; ring]
  rw [heatKernel_convolution_add hr hq]
  congr 1
  ring
/-- The double kernel occurring in the positive-time composition is
absolutely integrable for every `L²` datum.  This is the Fubini input that
lets the concrete kernel identity descend to `WholeLineRealL2`. -/
theorem weightedMovingHeatMarkovKernel_comp_integrable
    {eta c r q x : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : WholeLineRealL2) :
    Integrable
      (fun p : ℝ × ℝ =>
        weightedMovingHeatMarkovKernel eta c r x p.1 *
          weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2)
      (volume.prod volume) := by
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatMarkovKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  have hJmeas : AEStronglyMeasurable J (volume.prod volume) := by
    apply Measurable.aestronglyMeasurable
    dsimp [J]
    exact (((weightedMovingHeatMarkovKernel_measurable eta c r).comp
        (measurable_const.prodMk measurable_fst)).mul
      ((weightedMovingHeatMarkovKernel_measurable eta c q).comp
        (measurable_fst.prodMk measurable_snd))).mul
      ((Lp.stronglyMeasurable Z).measurable.comp measurable_snd)
  have hsum : 0 < r + q := add_pos hr hq
  have hsections : ∀ z : ℝ, Integrable (fun y : ℝ => J (y, z)) := by
    intro z
    have hbound : ∀ y : ℝ,
        |weightedMovingHeatMarkovKernel eta c q y z * Z z| ≤
          (1 / Real.sqrt (4 * Real.pi * q)) * |Z z| := by
      intro y
      rw [abs_mul, abs_of_nonneg
        (weightedMovingHeatMarkovKernel_nonneg hq eta c y z)]
      exact mul_le_mul_of_nonneg_right
        (by
          unfold weightedMovingHeatMarkovKernel
          exact heatKernel_pointwise_bound hq _)
        (abs_nonneg _)
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ =>
          weightedMovingHeatMarkovKernel eta c q y z * Z z) volume := by
      apply Measurable.aestronglyMeasurable
      exact ((weightedMovingHeatMarkovKernel_measurable eta c q).comp
        (measurable_id.prodMk measurable_const)).mul measurable_const
    simpa [J, mul_assoc] using
      (weightedMovingHeatMarkovKernel_row_integrable hr eta c x).mul_bdd
        hmeas (by
          simpa [Real.norm_eq_abs] using
            (Filter.Eventually.of_forall hbound))
  have hnorm_sections :
      (fun z : ℝ => ∫ y : ℝ, ‖J (y, z)‖) =
        fun z : ℝ =>
          ‖weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z‖ := by
    funext z
    calc
      (∫ y : ℝ, ‖J (y, z)‖) =
          |Z z| *
            (∫ y : ℝ,
              weightedMovingHeatMarkovKernel eta c r x y *
                weightedMovingHeatMarkovKernel eta c q y z) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        rw [Real.norm_eq_abs]
        dsimp [J]
        rw [abs_mul, abs_mul,
          abs_of_nonneg
            (weightedMovingHeatMarkovKernel_nonneg hr eta c x y),
          abs_of_nonneg
            (weightedMovingHeatMarkovKernel_nonneg hq eta c y z)]
        ring
      _ = |Z z| *
          weightedMovingHeatMarkovKernel eta c (r + q) x z := by
        rw [weightedMovingHeatMarkovKernel_convolution_add hr hq]
      _ = ‖weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z‖ := by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg
            (weightedMovingHeatMarkovKernel_nonneg hsum eta c x z)]
        ring
  refine (integrable_prod_iff' hJmeas).2
    ⟨Filter.Eventually.of_forall hsections, ?_⟩
  rw [hnorm_sections]
  exact (weightedMovingHeatMarkovKernel_mul_integrable hsum x Z).norm
/-- The concrete weighted heat integral only depends on the a.e. class of
its datum. -/
theorem weightedMovingHeatEta_congr_ae
    {eta c t : ℝ} {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (x : ℝ) :
    weightedMovingHeatEta eta c t f x =
      weightedMovingHeatEta eta c t g x := by
  unfold weightedMovingHeatEta
  congr 1
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]
/-- First spatial Gaussian derivatives respect heat-kernel convolution. -/
theorem deriv_heatKernel_convolution_add
    {r q X A : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (∫ y : ℝ,
        deriv (fun z : ℝ => heatKernel r z) (X - y) *
          heatKernel q (y - A)) =
      deriv (fun z : ℝ => heatKernel (r + q) z) (X - A) := by
  let f : ℝ → ℝ := fun y => heatKernel q (y - A)
  let M : ℝ := 1 / Real.sqrt (4 * Real.pi * q)
  have hfmeas : AEStronglyMeasurable f volume := by
    dsimp [f]
    exact (heatKernel_continuous hq).comp
      (continuous_id.sub continuous_const) |>.aestronglyMeasurable
  have hfbound : ∀ y, |f y| ≤ M := by
    intro y
    dsimp [f, M]
    rw [abs_of_nonneg (heatKernel_nonneg hq _)]
    exact heatKernel_pointwise_bound hq _
  have hdiff := Chemotaxis.Paper1.ConvLeibniz.heatConvolution_space_deriv
    (f := f) (t := r) (x := X) (M := M) hr hfmeas hfbound
  have hfun : (fun z : ℝ => heatSemigroup r f z) =
      fun z : ℝ => heatKernel (r + q) (z - A) := by
    funext z
    unfold heatSemigroup
    dsimp [f]
    exact heatKernel_convolution_add
      (t := r) (s := q) (x := z) (z := A) hr hq
  calc
    (∫ y : ℝ,
        deriv (fun z : ℝ => heatKernel r z) (X - y) *
          heatKernel q (y - A)) =
        deriv (fun z : ℝ => heatSemigroup r f z) X := by
      rw [hdiff.deriv]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [f]
      rw [deriv_heatKernel_translated_left hr X y,
        deriv_heatKernel hr (X - y)]
    _ = deriv (fun z : ℝ => heatKernel (r + q) (z - A)) X := by
      rw [hfun]
    _ = deriv (fun z : ℝ => heatKernel (r + q) z) (X - A) := by
      rw [deriv_heatKernel_translated_left (add_pos hr hq) X A,
        deriv_heatKernel (add_pos hr hq) (X - A)]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- The signed first-derivative kernel composes with a later heat step by
addition of the two positive times. -/
theorem weightedMovingHeatGradientKernel_convolution_add
    {eta c r q x z : ℝ} (hr : 0 < r) (hq : 0 < q) :
    weightedMovingHeatGrowth eta c q *
        (∫ y : ℝ,
          weightedMovingHeatGradientKernel eta c r x y *
            weightedMovingHeatMarkovKernel eta c q y z) =
      weightedMovingHeatGradientKernel eta c (r + q) x z := by
  let d : ℝ := c - 2 * eta
  let X : ℝ := x + d * r
  let A : ℝ := z - d * q
  unfold weightedMovingHeatGradientKernel weightedMovingHeatMarkovKernel
  rw [show (fun y : ℝ =>
      weightedMovingHeatGrowth eta c r *
          deriv (fun w : ℝ => heatKernel r w)
            (x + (c - 2 * eta) * r - y) *
        heatKernel q (y + (c - 2 * eta) * q - z)) =
      fun y => weightedMovingHeatGrowth eta c r *
        (deriv (fun w : ℝ => heatKernel r w) (X - y) *
          heatKernel q (y - A)) by
    funext y
    dsimp [X, A, d]
    ring_nf]
  rw [integral_const_mul,
    deriv_heatKernel_convolution_add (r := r) (q := q)
      (X := X) (A := A) hr hq]
  have hgrowth : weightedMovingHeatGrowth eta c q *
      weightedMovingHeatGrowth eta c r =
      weightedMovingHeatGrowth eta c (r + q) := by
    unfold weightedMovingHeatGrowth
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hgrowth]
  congr 1
  dsimp [X, A, d]
  ring_nf
/-- Absolute integrability of the heat-gradient/heat double kernel against
an arbitrary `L²` datum.  This is the Fubini input for semigroup
composition. -/
theorem weightedMovingHeatGradientKernel_comp_integrable
    {eta c r q x : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : WholeLineRealL2) :
    Integrable
      (fun p : ℝ × ℝ =>
        weightedMovingHeatGradientKernel eta c r x p.1 *
          weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2)
      (volume.prod volume) := by
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatGradientKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  let K : ℝ :=
    (∫ z : ℝ,
        weightedMovingHeatMarkovKernel eta c q (0 : ℝ) z ^ (2 : ℝ)) ^
          (1 / (2 : ℝ)) *
      (∫ z : ℝ, Z z ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  have hJmeas : AEStronglyMeasurable J (volume.prod volume) := by
    apply Measurable.aestronglyMeasurable
    dsimp [J]
    exact (((weightedMovingHeatGradientKernel_measurable
      (eta := eta) (c := c) hr).comp
        (measurable_const.prodMk measurable_fst)).mul
      ((weightedMovingHeatMarkovKernel_measurable eta c q).comp
        (measurable_fst.prodMk measurable_snd))).mul
      ((Lp.stronglyMeasurable Z).measurable.comp measurable_snd)
  have hsections : ∀ y : ℝ, Integrable (fun z : ℝ => J (y, z)) := by
    intro y
    have hraw := (weightedMovingHeatMarkovKernel_mul_integrable
      (eta := eta) (c := c) hq y Z).const_mul
        (weightedMovingHeatGradientKernel eta c r x y)
    simpa [J, mul_assoc] using hraw
  have hrowSq : ∀ y : ℝ,
      (∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c q y z ^ (2 : ℝ)) =
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c q (0 : ℝ) z ^ (2 : ℝ) := by
    intro y
    unfold weightedMovingHeatMarkovKernel
    have hshift (a : ℝ) :
        (∫ z : ℝ, heatKernel q (a - z) ^ (2 : ℝ)) =
          ∫ z : ℝ, heatKernel q z ^ (2 : ℝ) := by
      calc
        (∫ z : ℝ, heatKernel q (a - z) ^ (2 : ℝ)) =
            ∫ z : ℝ, (fun w : ℝ => heatKernel q w ^ (2 : ℝ))
              (z + (-a)) := by
                apply integral_congr_ae
                filter_upwards with z
                rw [← heatKernel_neg]
                congr 3
                ring
        _ = ∫ z : ℝ, heatKernel q z ^ (2 : ℝ) :=
          integral_add_right_eq_self
            (fun w : ℝ => heatKernel q w ^ (2 : ℝ)) (-a)
    rw [hshift (y + (c - 2 * eta) * q)]
    simpa only [zero_add] using (hshift ((c - 2 * eta) * q)).symm
  have hholder : ∀ y : ℝ,
      ∫ z : ℝ, ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ ≤ K := by
    intro y
    have hheat : MemLp (weightedMovingHeatMarkovKernel eta c q y)
        (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using weightedMovingHeatMarkovKernel_memLp_two
        (eta := eta) (c := c) hq y
    have hZ : MemLp (Z : ℝ → ℝ) (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using Lp.memLp Z
    have hraw := integral_mul_norm_le_Lp_mul_Lq
      (p := (2 : ℝ)) (q := (2 : ℝ)) (μ := volume)
      (f := weightedMovingHeatMarkovKernel eta c q y) (g := (Z : ℝ → ℝ))
      Real.HolderConjugate.two_two hheat hZ
    calc
      ∫ z : ℝ, ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ ≤
          (∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z ^ (2 : ℝ)) ^
                (1 / (2 : ℝ)) *
            (∫ z : ℝ, Z z ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hraw
      _ = K := by rw [hrowSq y]
  have hsecMeas : AEStronglyMeasurable
      (fun y : ℝ => ∫ z : ℝ, ‖J (y, z)‖) volume :=
    hJmeas.norm.integral_prod_right'
  have hmajorInt : Integrable
      (fun y : ℝ => K *
        |weightedMovingHeatGradientKernel eta c r x y|) volume :=
    (weightedMovingHeatGradientKernel_abs_row_integrable
      (eta := eta) (c := c) hr x).const_mul K
  have hsecBound : ∀ y : ℝ,
      (∫ z : ℝ, ‖J (y, z)‖) ≤
        K * |weightedMovingHeatGradientKernel eta c r x y| := by
    intro y
    rw [show (∫ z : ℝ, ‖J (y, z)‖) =
        |weightedMovingHeatGradientKernel eta c r x y| *
          ∫ z : ℝ,
            ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      simp only [abs_mul]
      ring]
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (hholder y) (abs_nonneg _)
  exact (integrable_prod_iff hJmeas).2
    ⟨Eventually.of_forall hsections,
      hmajorInt.mono' hsecMeas (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hsecBound y)⟩
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Integrability of a translated inverse-square-root singularity. -/
theorem intervalIntegrable_sub_rpow_neg_half_between
    (a b : ℝ) :
    IntervalIntegrable (fun q : ℝ => (b - q) ^ (-(1 / 2 : ℝ)))
      volume a b := by
  have hbase : IntervalIntegrable
      (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume (b - b) (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcomp := (hbase.comp_sub_left b).symm
  simpa only [sub_sub_cancel, sub_self, sub_zero] using hcomp
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The scalar weighted heat-gradient depends only on the almost-everywhere
class of its `L²` datum. -/
theorem weightedMovingHeatGradientEta_congr_ae
    {eta c t : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume] g) (x : ℝ) :
    weightedMovingHeatGradientEta eta c t f x =
      weightedMovingHeatGradientEta eta c t g x := by
  unfold weightedMovingHeatGradientEta
  congr 1
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]
/-- A bounded measurable datum has the scalar weighted heat-gradient as the
classical spatial derivative of its positive-time weighted heat orbit. -/
theorem weightedMovingHeatEta_spatial_hasDerivAt_of_bounded
    {eta c t x C : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf : ∀ y, |f y| ≤ C) :
    HasDerivAt (weightedMovingHeatEta eta c t f)
      (weightedMovingHeatGradientEta eta c t f x) x := by
  have hbase := wholeLineDriftHeatOp_spatial_hasDerivAt_of_bounded
    (d := c - 2 * eta) (x := x) ht hf_meas hf
  have hscaled := hbase.const_mul (weightedMovingHeatGrowth eta c t)
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  refine (hscaled.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)).congr_deriv (Eq.symm ?_)
  · unfold weightedMovingHeatEta weightedMovingHeatMarkovKernel
      wholeLineDriftHeatOp wholeLineCauchyMovingHeatOp
      wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
    congr 1
    rw [← mul_assoc, hexp, one_mul]
  · unfold weightedMovingHeatGradientEta wholeLineDriftHeatGradOp
      wholeLineCauchyHeatGradOp
    congr 1
    have hintegrand : (fun y : ℝ => Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y))
              (x + (c - 2 * eta) * t) * f y)) =
        fun y => Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * eta) * t - y) * f y) := by
      funext y
      rw [deriv_comp_sub_const]
    rw [hintegrand, integral_const_mul, ← mul_assoc, hexp, one_mul]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Joint measurability of a scalar source passes through the moving
weighted heat-gradient kernel.  The global closed form of the Gaussian
derivative handles the totalized nonpositive-lag branch, so no exceptional
time slice has to be removed by hand. -/
theorem weightedMovingHeatGradientEta_history_stronglyMeasurable_of_joint_measurable
    {eta c tau : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    StronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatGradientEta eta c (tau - z.1) (f z.1) z.2) := by
  let raw : (ℝ × ℝ) × ℝ → ℝ := fun z =>
    deriv (fun w : ℝ => heatKernel (tau - z.1.1) w)
        (z.1.2 + (c - 2 * eta) * (tau - z.1.1) - z.2) *
      f z.1.1 z.2
  have hraw : StronglyMeasurable raw := by
    apply Measurable.stronglyMeasurable
    have hfraw : Measurable (fun z : (ℝ × ℝ) × ℝ =>
        f z.1.1 z.2) :=
      hf.comp (measurable_fst.fst.prodMk measurable_snd)
    dsimp only [raw]
    simp_rw [Chemotaxis.IntervalNeumannFullKernel.deriv_heatKernel_global]
    unfold heatKernel
    fun_prop
  have hint : StronglyMeasurable
      (fun z : ℝ × ℝ => ∫ y : ℝ, raw (z, y)) :=
    hraw.integral_prod_right'
  have hgrowth : Continuous (fun z : ℝ × ℝ =>
      weightedMovingHeatGrowth eta c (tau - z.1)) := by
    dsimp only [weightedMovingHeatGrowth]
    fun_prop
  have hprod := hgrowth.stronglyMeasurable.mul hint
  exact hprod
/-- Pointwise semigroup composition for the concrete representatives of an
`L²` datum.  The existing operator semigroup law only gives equality almost
everywhere; this pointwise form is what classical spatial differentiation
needs. -/
theorem weightedMovingHeatEta_comp_l2_data
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : WholeLineRealL2) (x : ℝ) :
    weightedMovingHeatEta eta c r
        (weightedMovingHeatEta eta c q (Z : ℝ → ℝ)) x =
      weightedMovingHeatEta eta c (r + q) (Z : ℝ → ℝ) x := by
  unfold weightedMovingHeatEta
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatMarkovKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun y z : ℝ => J (y, z))
    (weightedMovingHeatMarkovKernel_comp_integrable
      (eta := eta) (c := c) (x := x) hr hq Z)
  rw [show
      (∫ y : ℝ,
          weightedMovingHeatMarkovKernel eta c r x y *
            (weightedMovingHeatGrowth eta c q *
              ∫ z : ℝ,
                weightedMovingHeatMarkovKernel eta c q y z * Z z)) =
        weightedMovingHeatGrowth eta c q *
          ∫ y : ℝ, ∫ z : ℝ, J (y, z) by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [show
        (∫ z : ℝ, J (y, z)) =
          weightedMovingHeatMarkovKernel eta c r x y *
            ∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z * Z z by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      ring]
    ring]
  rw [hswap]
  have hkernelComp :
      (∫ z : ℝ, ∫ y : ℝ, J (y, z)) =
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [J]
    rw [integral_mul_const]
    rw [weightedMovingHeatMarkovKernel_convolution_add hr hq]
  rw [hkernelComp]
  have hgrowthComp : weightedMovingHeatGrowth eta c r *
      (weightedMovingHeatGrowth eta c q *
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z) =
      weightedMovingHeatGrowth eta c (r + q) *
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z := by
    unfold weightedMovingHeatGrowth
    rw [← mul_assoc, ← Real.exp_add]
    congr 1
    ring_nf
  exact hgrowthComp
/-- The concrete scalar gradient is the integral operator associated with
the weighted gradient kernel. -/
theorem weightedMovingHeatGradientEta_eq_kernel_integral
    (eta c t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    weightedMovingHeatGradientEta eta c t f x =
      ∫ y : ℝ, weightedMovingHeatGradientKernel eta c t x y * f y := by
  unfold weightedMovingHeatGradientKernel weightedMovingHeatGradientEta
  rw [show (fun y : ℝ => weightedMovingHeatGrowth eta c t *
      deriv (fun z : ℝ => heatKernel t z)
        (x + (c - 2 * eta) * t - y) * f y) =
      fun y => weightedMovingHeatGrowth eta c t *
        (deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y) * f y) by
    funext y
    ring]
  rw [integral_const_mul]
/-- Pointwise gradient/semigroup composition for an `L²` datum. -/
theorem weightedMovingHeatGradientEta_comp_l2_data
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : WholeLineRealL2) (x : ℝ) :
    weightedMovingHeatGradientEta eta c r
        (weightedMovingHeatEta eta c q (Z : ℝ → ℝ)) x =
      weightedMovingHeatGradientEta eta c (r + q)
        (Z : ℝ → ℝ) x := by
  rw [weightedMovingHeatGradientEta_eq_kernel_integral,
    weightedMovingHeatGradientEta_eq_kernel_integral]
  unfold weightedMovingHeatEta
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatGradientKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  have hswap := integral_integral_swap
    (f := fun y z : ℝ => J (y, z))
    (weightedMovingHeatGradientKernel_comp_integrable
      (eta := eta) (c := c) (x := x) hr hq Z)
  rw [show
      (∫ y : ℝ,
          weightedMovingHeatGradientKernel eta c r x y *
            (weightedMovingHeatGrowth eta c q *
              ∫ z : ℝ,
                weightedMovingHeatMarkovKernel eta c q y z * Z z)) =
        weightedMovingHeatGrowth eta c q *
          ∫ y : ℝ, ∫ z : ℝ, J (y, z) by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [show
        (∫ z : ℝ, J (y, z)) =
          weightedMovingHeatGradientKernel eta c r x y *
            ∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z * Z z by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      ring]
    ring]
  rw [hswap]
  have hkernelComp :
      weightedMovingHeatGrowth eta c q *
          (∫ z : ℝ, ∫ y : ℝ, J (y, z)) =
        ∫ z : ℝ,
          weightedMovingHeatGradientKernel eta c (r + q) x z * Z z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp [J]
    rw [integral_mul_const, ← mul_assoc]
    rw [weightedMovingHeatGradientKernel_convolution_add hr hq]
  exact hkernelComp
/-- Positive weighted heat time maps `L²` data to bounded scalar
representatives. -/
theorem weightedMovingHeatEta_l2_data_bounded
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    ∃ C : ℝ, ∀ x,
      |weightedMovingHeatEta eta c t (Z : ℝ → ℝ) x| ≤ C := by
  let C : ℝ := weightedMovingHeatGrowth eta c t *
    heatKernelLpNormClosedForm t 2 *
      (∫ y : ℝ, ‖(Z : ℝ → ℝ) y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  refine ⟨C, fun x => ?_⟩
  have hZmem : MemLp (Z : ℝ → ℝ) (ENNReal.ofReal 2) volume := by
    simpa using (Lp.memLp Z)
  have hheat := heatSemigroup_Lp_Linfty_smoothing_abs
    (f := (Z : ℝ → ℝ)) ht Real.HolderConjugate.two_two
      (x + (c - 2 * eta) * t) hZmem
  unfold weightedMovingHeatEta weightedMovingHeatMarkovKernel
  rw [abs_mul, abs_of_pos
    (show 0 < weightedMovingHeatGrowth eta c t by
      exact Real.exp_pos _)]
  change weightedMovingHeatGrowth eta c t *
      |heatSemigroup t (Z : ℝ → ℝ)
        (x + (c - 2 * eta) * t)| ≤ C
  simpa only [C, mul_assoc] using
    (mul_le_mul_of_nonneg_left hheat
      (show 0 ≤ weightedMovingHeatGrowth eta c t by
        exact Real.exp_nonneg _))
/-- Every positive weighted heat slice of an `L²` datum is classically
spatially differentiable, with derivative given by the concrete gradient
kernel.  The proof regularizes for half the heat time, so it assumes no
pointwise bound on the original datum. -/
theorem weightedMovingHeatEta_spatial_hasDerivAt_l2_data
    {eta c t x : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    HasDerivAt (weightedMovingHeatEta eta c t (Z : ℝ → ℝ))
      (weightedMovingHeatGradientEta eta c t (Z : ℝ → ℝ) x) x := by
  let q : ℝ := t / 2
  have hq : 0 < q := half_pos ht
  obtain ⟨C, hC⟩ := weightedMovingHeatEta_l2_data_bounded
    (eta := eta) (c := c) hq Z
  have hmeas := (weightedMovingHeatEta_l2_data
    (eta := eta) (c := c) hq Z).1
  have houter := weightedMovingHeatEta_spatial_hasDerivAt_of_bounded
    (eta := eta) (c := c) (t := q) (x := x) hq hmeas hC
  convert houter using 1
  · funext y
    rw [weightedMovingHeatEta_comp_l2_data hq hq Z y]
    congr 3
    dsimp [q]
    ring
  · rw [weightedMovingHeatGradientEta_comp_l2_data hq hq Z x]
    congr 3
    dsimp [q]
    ring
/-- Value-level companion to the gradient conjugation estimate. -/
theorem weightedMovingHeatEta_abs_le_of_exp_raw_bound
    {eta c t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    {raw : ℝ → ℝ}
    (hraw_meas : AEStronglyMeasurable raw volume)
    (hraw_bound : ∀ y, |raw y| ≤ K) (x : ℝ) :
    |weightedMovingHeatEta eta c t
        (fun y => Real.exp (eta * y) * raw y) x| ≤
      Real.exp t * Real.exp (eta * x) * K := by
  have hconj := exp_mul_movingFrameHeatOp_eq_weightedMovingHeatEta
    (eta := eta) (c := c) ht raw x
  have hV := wholeLineCauchyHeatOp_abs_bound_of_nonneg_time
    hraw_bound hK hraw_meas ht.le (x + c * t)
  let S : ℝ := weightedMovingHeatEta eta c t
    (fun y => Real.exp (eta * y) * raw y) x
  let V : ℝ := movingFrameHeatOp c t raw x
  have hexp_cancel : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hS : S = Real.exp t * (Real.exp (eta * x) * V) := by
    calc
      S = 1 * S := by ring
      _ = Real.exp t * (Real.exp (-t) * S) := by
        rw [← mul_assoc, hexp_cancel]
      _ = Real.exp t * (Real.exp (eta * x) * V) := by
        rw [hconj]
  rw [show weightedMovingHeatEta eta c t
      (fun y => Real.exp (eta * y) * raw y) x = S from rfl, hS,
    abs_mul, abs_mul, abs_of_pos (Real.exp_pos t),
    abs_of_pos (Real.exp_pos (eta * x))]
  have hV' : |V| ≤ K := by
    simpa only [V, movingFrameHeatOp] using hV
  calc
    Real.exp t * (Real.exp (eta * x) * |V|) ≤
        Real.exp t * (Real.exp (eta * x) * K) := by gcongr
    _ = Real.exp t * Real.exp (eta * x) * K := by ring
/-- The exact-weight heat gradient can be estimated from a uniform bound on
the *unweighted* forcing.  The exponential conjugation keeps the target
weight exact, while the unweighted Gaussian derivative contributes only the
integrable half-order endpoint singularity. -/
theorem weightedMovingHeatGradientEta_abs_le_of_exp_raw_bound_l2
    {eta c t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    {raw : ℝ → ℝ}
    (hraw_meas : AEStronglyMeasurable raw volume)
    (hraw_bound : ∀ y, |raw y| ≤ K)
    (F : WholeLineRealL2)
    (hFrep : ((F : ℝ → ℝ) =ᵐ[volume]
      fun y => Real.exp (eta * y) * raw y))
    (x : ℝ) :
    |weightedMovingHeatGradientEta eta c t
        (fun y => Real.exp (eta * y) * raw y) x| ≤
      Real.exp t * Real.exp (eta * x) *
        (((2 / Real.sqrt (4 * Real.pi)) * K) *
            t ^ (-(1 / 2 : ℝ)) + |eta| * K) := by
  have hgrowth_ne : weightedMovingHeatGrowth eta c t ≠ 0 := by
    unfold weightedMovingHeatGrowth
    exact Real.exp_ne_zero _
  have hgrad_kernel :=
    weightedMovingHeatGradientKernel_row_mul_l2_integrable
      (eta := eta) (c := c) ht x F
  have hgrad_int : Integrable (fun y : ℝ =>
      deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y) *
        (Real.exp (eta * y) * raw y)) volume := by
    have hscaled := hgrad_kernel.const_mul
      (weightedMovingHeatGrowth eta c t)⁻¹
    refine hscaled.congr ?_
    filter_upwards [hFrep] with y hy
    rw [hy]
    unfold weightedMovingHeatGradientKernel
    field_simp [hgrowth_ne]
  have hheat_int : Integrable (fun y : ℝ =>
      weightedMovingHeatMarkovKernel eta c t x y *
        (Real.exp (eta * y) * raw y)) volume := by
    refine (weightedMovingHeatMarkovKernel_mul_integrable
      (eta := eta) (c := c) ht x F).congr ?_
    filter_upwards [hFrep] with y hy
    rw [hy]
  have hgrad_conj :=
    exp_mul_movingFrameHeatGradOp_eq_weightedMovingHeatGradientEta_sub
      (eta := eta) (c := c) ht raw x hgrad_int hheat_int
  have hheat_conj :=
    exp_mul_movingFrameHeatOp_eq_weightedMovingHeatEta
      (eta := eta) (c := c) ht raw x
  let G : ℝ := weightedMovingHeatGradientEta eta c t
    (fun y => Real.exp (eta * y) * raw y) x
  let S : ℝ := weightedMovingHeatEta eta c t
    (fun y => Real.exp (eta * y) * raw y) x
  let D : ℝ := movingFrameHeatGradOp c t raw x
  let V : ℝ := movingFrameHeatOp c t raw x
  have hexp_cancel : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hGsub : G - eta * S =
      Real.exp t * (Real.exp (eta * x) * D) := by
    calc
      G - eta * S = 1 * (G - eta * S) := by ring
      _ = Real.exp t * (Real.exp (-t) * (G - eta * S)) := by
        rw [← mul_assoc, hexp_cancel]
      _ = Real.exp t * (Real.exp (eta * x) * D) := by
        rw [hgrad_conj]
  have hS : S = Real.exp t * (Real.exp (eta * x) * V) := by
    calc
      S = 1 * S := by ring
      _ = Real.exp t * (Real.exp (-t) * S) := by
        rw [← mul_assoc, hexp_cancel]
      _ = Real.exp t * (Real.exp (eta * x) * V) := by
        rw [hheat_conj]
  have hG : G = Real.exp t * Real.exp (eta * x) * (D + eta * V) := by
    rw [show G = (G - eta * S) + eta * S by ring, hGsub, hS]
    ring
  have hD : |D| ≤ ((2 / Real.sqrt (4 * Real.pi)) * K) *
      t ^ (-(1 / 2 : ℝ)) := by
    simpa only [D, movingFrameHeatGradOp, Real.norm_eq_abs] using
      wholeLineCauchyHeatGradOp_norm_le_rpow ht hK hraw_bound
        (x + c * t)
  have hV : |V| ≤ K := by
    simpa only [V, movingFrameHeatOp] using
      wholeLineCauchyHeatOp_abs_bound_of_nonneg_time hraw_bound hK
        hraw_meas ht.le (x + c * t)
  rw [show weightedMovingHeatGradientEta eta c t
      (fun y => Real.exp (eta * y) * raw y) x = G from rfl, hG,
    abs_mul, abs_mul, abs_of_pos (Real.exp_pos t),
    abs_of_pos (Real.exp_pos (eta * x))]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  calc
    |D + eta * V| ≤ |D| + |eta * V| := abs_add_le _ _
    _ = |D| + |eta| * |V| := by rw [abs_mul]
    _ ≤ ((2 / Real.sqrt (4 * Real.pi)) * K) *
          t ^ (-(1 / 2 : ℝ)) + |eta| * K := by
      gcongr
/-- Joint measurability of the scalar weighted heat-value history.  This
local copy is kept in the gradient construction so that neither scalar
history measurability nor a choice of `Lp` representatives is exposed to the
eventual capstone. -/
theorem weightedMovingHeatEta_history_stronglyMeasurable_gradientNatural
    {eta c tau : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    StronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatEta eta c (tau - z.1) (f z.1) z.2) := by
  let raw : (ℝ × ℝ) × ℝ → ℝ := fun z =>
    weightedMovingHeatMarkovKernel eta c (tau - z.1.1) z.1.2 z.2 *
      f z.1.1 z.2
  have hraw : StronglyMeasurable raw := by
    apply Measurable.stronglyMeasurable
    have hfraw : Measurable (fun z : (ℝ × ℝ) × ℝ =>
        f z.1.1 z.2) :=
      hf.comp (measurable_fst.fst.prodMk measurable_snd)
    dsimp only [raw, weightedMovingHeatMarkovKernel, heatKernel]
    fun_prop
  have hint : StronglyMeasurable
      (fun z : ℝ × ℝ => ∫ y : ℝ, raw (z, y)) :=
    hraw.integral_prod_right'
  have hgrowth : Continuous (fun z : ℝ × ℝ =>
      weightedMovingHeatGrowth eta c (tau - z.1)) := by
    dsimp only [weightedMovingHeatGrowth]
    fun_prop
  have hprod := hgrowth.stronglyMeasurable.mul hint
  exact hprod
/-- Differentiate a scalar weighted heat history whose forcing slices are
represented in exact-weight `L²`.  The spatial derivative is supplied by the
positive-time `L²` heat smoothing theorem, rather than by a pointwise bound
or a spatial derivative of the forcing. -/
theorem weightedMovingHeatValueHistory_hasDerivAt_of_dominated_l2
    {eta c a r x rho : ℝ} {f : ℝ → ℝ → ℝ}
    {F : ℝ → WholeLineRealL2} {bound : ℝ → ℝ}
    (har : a < r) (hrho : 0 < rho)
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hvalue_meas : ∀ z ∈ Metric.ball x rho,
      AEStronglyMeasurable
        (fun q : ℝ => weightedMovingHeatEta eta c (r - q) (f q) z)
        (volume.restrict (Set.uIoc a r)))
    (hvalue_int : IntervalIntegrable
      (fun q : ℝ => weightedMovingHeatEta eta c (r - q) (f q) x)
      volume a r)
    (hgrad_meas : AEStronglyMeasurable
      (fun q : ℝ => weightedMovingHeatGradientEta eta c (r - q) (f q) x)
      (volume.restrict (Set.uIoc a r)))
    (hbound_int : IntervalIntegrable bound volume a r)
    (hbound : ∀ᵐ q : ℝ ∂volume, q ∈ Set.uIoc a r →
      ∀ z ∈ Metric.ball x rho,
        ‖weightedMovingHeatGradientEta eta c (r - q) (f q) z‖ ≤
          bound q) :
    HasDerivAt (weightedMovingHeatValueHistory eta c a r f)
      (weightedMovingHeatGradientHistory eta c a r f x) x := by
  have hne : ∀ᵐ q : ℝ ∂volume, q ≠ r := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  unfold weightedMovingHeatValueHistory weightedMovingHeatGradientHistory
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := r)
    (F := fun z q => weightedMovingHeatEta eta c (r - q) (f q) z)
    (F' := fun z q => weightedMovingHeatGradientEta eta c (r - q) (f q) z)
    (x₀ := x) (s := Metric.ball x rho) (bound := bound)
    (Metric.ball_mem_nhds x hrho)
    ?hF_meas hvalue_int hgrad_meas hbound hbound_int ?h_diff).2
  · filter_upwards [Metric.ball_mem_nhds x hrho] with z hz
    exact hvalue_meas z hz
  · filter_upwards [hne] with q hqr hqI z _hz
    rw [Set.uIoc_of_le har.le, Set.mem_Ioc] at hqI
    have hq_lt : q < r := lt_of_le_of_ne hqI.2 hqr
    have hbase := weightedMovingHeatEta_spatial_hasDerivAt_l2_data
      (eta := eta) (c := c) (x := z) (sub_pos.mpr hq_lt) (F q)
    refine (hbase.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)).congr_deriv (Eq.symm ?_)
    · exact (weightedMovingHeatEta_congr_ae (hFrep q hqI) y).symm
    · exact
        (weightedMovingHeatGradientEta_congr_ae (hFrep q hqI) z).symm
end Chemotaxis.Paper1
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
open Chemotaxis

theorem solution
    {eta c a r x K : ℝ} (har : a < r) (hK : 0 ≤ K)
    {f raw : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hjoint : Measurable (Function.uncurry f))
    (hraw_meas : ∀ q ∈ Set.Ioc a r,
      AEStronglyMeasurable (raw q) volume)
    (hraw_bound : ∀ q ∈ Set.Ioc a r, ∀ y, |raw q y| ≤ K)
    (hfactor : ∀ q ∈ Set.Ioc a r, ∀ y,
      f q y = Real.exp (eta * y) * raw q y) :
    HasDerivAt (weightedMovingHeatValueHistory eta c a r f)
      (weightedMovingHeatGradientHistory eta c a r f x) x := by
  let H : ℝ := r - a
  let E : ℝ := Real.exp H * Real.exp (|eta| * (|x| + 1))
  let A : ℝ := E * ((2 / Real.sqrt (4 * Real.pi)) * K)
  let B : ℝ := E * (|eta| * K)
  let bound : ℝ → ℝ := fun q =>
    A * (r - q) ^ (-(1 / 2 : ℝ)) + B
  have hvalueJoint :=
    weightedMovingHeatEta_history_stronglyMeasurable_gradientNatural
      (eta := eta) (c := c) (tau := r) hjoint
  have hgradJoint :=
    weightedMovingHeatGradientEta_history_stronglyMeasurable_of_joint_measurable
      (eta := eta) (c := c) (tau := r) hjoint
  have hvalue_meas_global : ∀ z : ℝ, AEStronglyMeasurable
      (fun q : ℝ => weightedMovingHeatEta eta c (r - q) (f q) z)
      volume := by
    intro z
    exact (hvalueJoint.comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hgrad_meas_global : ∀ z : ℝ, AEStronglyMeasurable
      (fun q : ℝ =>
        weightedMovingHeatGradientEta eta c (r - q) (f q) z)
      volume := by
    intro z
    exact (hgradJoint.comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hvalue_int : IntervalIntegrable
      (fun q : ℝ => weightedMovingHeatEta eta c (r - q) (f q) x)
      volume a r := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le har.le]
    let C : ℝ := Real.exp H * Real.exp (eta * x) * K
    have hC : 0 ≤ C := by dsimp [C]; positivity
    apply IntegrableOn.of_bound measure_Icc_lt_top
      ((hvalue_meas_global x).mono_measure Measure.restrict_le_self) C
    have hnea : ∀ᵐ q : ℝ ∂volume.restrict (Set.Icc a r), q ≠ a :=
      (Measure.ae_ne volume a).filter_mono ae_restrict_le
    have hner : ∀ᵐ q : ℝ ∂volume.restrict (Set.Icc a r), q ≠ r :=
      (Measure.ae_ne volume r).filter_mono ae_restrict_le
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnea, hner]
      with q hq hqa hqr
    have hqoc : q ∈ Set.Ioc a r :=
      ⟨lt_of_le_of_ne hq.1 (Ne.symm hqa), hq.2⟩
    have hlag : 0 < r - q := sub_pos.mpr (lt_of_le_of_ne hq.2 hqr)
    have hlagH : r - q ≤ H := by dsimp only [H]; linarith [hq.1]
    have heq : weightedMovingHeatEta eta c (r - q) (f q) x =
        weightedMovingHeatEta eta c (r - q)
          (fun y => Real.exp (eta * y) * raw q y) x :=
      weightedMovingHeatEta_congr_ae
        (Eventually.of_forall (hfactor q hqoc)) x
    rw [Real.norm_eq_abs, heq]
    calc
      |weightedMovingHeatEta eta c (r - q)
          (fun y => Real.exp (eta * y) * raw q y) x| ≤
          Real.exp (r - q) * Real.exp (eta * x) * K :=
        weightedMovingHeatEta_abs_le_of_exp_raw_bound hlag hK
          (hraw_meas q hqoc) (hraw_bound q hqoc) x
      _ ≤ Real.exp H * Real.exp (eta * x) * K := by
        gcongr
      _ = C := rfl
  have hbound_int : IntervalIntegrable bound volume a r := by
    have hs : IntervalIntegrable
        (fun q : ℝ => A * (r - q) ^ (-(1 / 2 : ℝ)))
        volume a r :=
      (intervalIntegrable_sub_rpow_neg_half_between a r).const_mul A
    have hc : IntervalIntegrable (fun _q : ℝ => B) volume a r :=
      intervalIntegrable_const
    simpa only [bound] using hs.add hc
  have hbound : ∀ᵐ q : ℝ ∂volume, q ∈ Set.uIoc a r →
      ∀ z ∈ Metric.ball x (1 : ℝ),
        ‖weightedMovingHeatGradientEta eta c (r - q) (f q) z‖ ≤
          bound q := by
    filter_upwards [Measure.ae_ne volume r] with q hqr hqI z hz
    rw [Set.uIoc_of_le har.le, Set.mem_Ioc] at hqI
    have hq_lt : q < r := lt_of_le_of_ne hqI.2 hqr
    have hlag : 0 < r - q := sub_pos.mpr hq_lt
    have hlagH : r - q ≤ H := by dsimp only [H]; linarith [hqI.1]
    have hFexp : (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun y => Real.exp (eta * y) * raw q y) :=
      (hFrep q hqI).trans (Eventually.of_forall (hfactor q hqI))
    have hpoint :=
      weightedMovingHeatGradientEta_abs_le_of_exp_raw_bound_l2
        (eta := eta) (c := c) hlag hK (hraw_meas q hqI)
          (hraw_bound q hqI) (F q) hFexp z
    have hzx : |z - x| < 1 := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hz
    have hzabs : |z| ≤ |x| + 1 := by
      calc
        |z| = |(z - x) + x| := by ring_nf
        _ ≤ |z - x| + |x| := abs_add_le _ _
        _ ≤ |x| + 1 := by linarith
    have hetaz : eta * z ≤ |eta| * (|x| + 1) := by
      calc
        eta * z ≤ |eta * z| := le_abs_self _
        _ = |eta| * |z| := abs_mul _ _
        _ ≤ |eta| * (|x| + 1) := by gcongr
    have hexpt : Real.exp (r - q) ≤ Real.exp H :=
      Real.exp_le_exp.mpr hlagH
    have hexpz : Real.exp (eta * z) ≤
        Real.exp (|eta| * (|x| + 1)) := Real.exp_le_exp.mpr hetaz
    have hinner : 0 ≤ ((2 / Real.sqrt (4 * Real.pi)) * K) *
          (r - q) ^ (-(1 / 2 : ℝ)) + |eta| * K := by
      positivity
    rw [Real.norm_eq_abs]
    calc
      |weightedMovingHeatGradientEta eta c (r - q) (f q) z| =
          |weightedMovingHeatGradientEta eta c (r - q)
            (fun y => Real.exp (eta * y) * raw q y) z| := by
        rw [weightedMovingHeatGradientEta_congr_ae
          (Eventually.of_forall (hfactor q hqI)) z]
      _ ≤ Real.exp (r - q) * Real.exp (eta * z) *
          (((2 / Real.sqrt (4 * Real.pi)) * K) *
            (r - q) ^ (-(1 / 2 : ℝ)) + |eta| * K) := hpoint
      _ ≤ Real.exp H * Real.exp (|eta| * (|x| + 1)) *
          (((2 / Real.sqrt (4 * Real.pi)) * K) *
            (r - q) ^ (-(1 / 2 : ℝ)) + |eta| * K) := by
        gcongr
      _ = bound q := by
        dsimp only [bound, A, B, E]
        ring
  apply weightedMovingHeatValueHistory_hasDerivAt_of_dominated_l2
    (eta := eta) (c := c) (F := F) har (by norm_num : (0 : ℝ) < 1)
      hFrep
  · intro z hz
    exact (hvalue_meas_global z).mono_measure Measure.restrict_le_self
  · exact hvalue_int
  · exact (hgrad_meas_global x).mono_measure Measure.restrict_le_self
  · exact hbound_int
  · exact hbound
