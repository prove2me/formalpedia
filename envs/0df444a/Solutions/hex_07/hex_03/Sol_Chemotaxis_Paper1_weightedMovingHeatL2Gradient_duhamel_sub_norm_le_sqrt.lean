-- Prove2me | solution 1 for Chemotaxis.Paper1.weightedMovingHeatL2Gradient_duhamel_sub_norm_le_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:44:12.294142+00:00
-- url     : https://prove2.me/submissions/bc0acccc-e5f8-43cf-b7ad-16b5a20e3f75

import Definitions.hex_26.hex_4c.Def_Chemotaxis_Paper1_WholeLineCauchySemigroupRestart
import Definitions.hex_03.hex_37.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityHeatGradientDuhamelHolder
import Definitions.hex_e1.hex_6c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityHeatGradientL2
import Mathlib
import Theorems.hex_75.hex_52.Thm_Chemotaxis_Paper1_weightedMovingHeatFullGenerator_local_integrable_bound
import Theorems.hex_52.hex_2e.Thm_Chemotaxis_Paper1_weightedMovingHeatSlopeErrorSchurData_toCLM_eq

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The native Bochner estimate for a whole-line `L²` Duhamel history. -/
theorem wholeLineRealL2_intervalIntegral_norm_le
    {a b : ℝ} (hab : a ≤ b) {Z : ℝ → WholeLineRealL2} :
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, ‖Z s‖ := by
  exact intervalIntegral.norm_integral_le_integral_norm hab
/-- A pointwise scalar majorant for the `L²` norm controls the Bochner
Duhamel history.  All integrability hypotheses are explicit, so this lemma
cannot silently use Mathlib's convention that a non-integrable integral is
zero. -/
theorem wholeLineRealL2_intervalIntegral_norm_le_of_majorant
    {a b : ℝ} (hab : a ≤ b) {Z : ℝ → WholeLineRealL2} {g : ℝ → ℝ}
    (hZ : IntervalIntegrable Z volume a b)
    (hg : IntervalIntegrable g volume a b)
    (hmajor : ∀ s ∈ Set.Icc a b, ‖Z s‖ ≤ g s) :
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, g s := by
  calc
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, ‖Z s‖ :=
      wholeLineRealL2_intervalIntegral_norm_le hab
    _ ≤ ∫ s in a..b, g s :=
      intervalIntegral.integral_mono_on hab hZ.norm hg hmajor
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
theorem weightedMovingHeatL2Semigroup_of_pos
    {eta c t : ℝ} (ht : 0 < t) :
    weightedMovingHeatL2Semigroup eta c t =
      weightedMovingHeatL2CLM eta c t ht := by
  simp only [weightedMovingHeatL2Semigroup, dif_pos ht]
theorem WholeLineL2SchurKernelData.toCLM_norm_le
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) : ‖hK.toCLM‖ ≤ C := by
  exact LinearMap.mkContinuous_norm_le _ hK.mass_nonneg hK.toL2Fun_norm_le
theorem weightedMovingHeatGeneratorMass_le_bound
    {eta c t : ℝ} (ht : 0 < t) :
    weightedMovingHeatGeneratorMass eta c t ≤
      weightedMovingHeatGeneratorMassBound eta c t := by
  let H2 : ℝ → ℝ := fun z =>
    |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z|
  let H1 : ℝ → ℝ := fun z =>
    |deriv (fun w : ℝ => heatKernel t w) z|
  let H0 : ℝ → ℝ := fun z => heatKernel t z
  let G : ℝ → ℝ := fun z =>
    weightedMovingHeatGrowth eta c t *
      (H2 z + |c - 2 * eta| * H1 z +
        |eta ^ 2 - c * eta| * H0 z)
  have hGint : Integrable G volume := by
    have h2 :=
      Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht
    have h1 := heatKernel_deriv_abs_integrable ht
    have h0 := heatKernel_integrable ht
    dsimp only [G, H2, H1, H0]
    exact ((h2.add (h1.const_mul |c - 2 * eta|)).add
      (h0.const_mul |eta ^ 2 - c * eta|)).const_mul
        (weightedMovingHeatGrowth eta c t)
  have hbaseInt := weightedMovingHeatGeneratorBase_abs_integrable
    (eta := eta) (c := c) ht
  have hpoint : ∀ z,
      |weightedMovingHeatGeneratorBase eta c t z| ≤ G z := by
    intro z
    have hg : 0 ≤ weightedMovingHeatGrowth eta c t := Real.exp_nonneg _
    have hk : 0 ≤ heatKernel t z := heatKernel_nonneg ht z
    unfold weightedMovingHeatGeneratorBase
    rw [abs_mul, abs_of_nonneg hg]
    dsimp only [G, H2, H1, H0]
    apply mul_le_mul_of_nonneg_left _ hg
    calc
      |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z +
          (c - 2 * eta) * deriv (fun w : ℝ => heatKernel t w) z +
          (eta ^ 2 - c * eta) * heatKernel t z| ≤
          |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z| +
            |(c - 2 * eta) * deriv (fun w : ℝ => heatKernel t w) z| +
            |(eta ^ 2 - c * eta) * heatKernel t z| := by
        exact (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      _ = |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z| +
            |c - 2 * eta| * |deriv (fun w : ℝ => heatKernel t w) z| +
            |eta ^ 2 - c * eta| * heatKernel t z := by
        rw [abs_mul, abs_mul, abs_of_nonneg hk]
  have hmono : weightedMovingHeatGeneratorMass eta c t ≤ ∫ z : ℝ, G z := by
    unfold weightedMovingHeatGeneratorMass
    exact integral_mono hbaseInt hGint hpoint
  have h2int : Integrable H2 volume :=
    Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht
  have h1int : Integrable H1 volume := heatKernel_deriv_abs_integrable ht
  have h0int : Integrable H0 volume := heatKernel_integrable ht
  have hG_eval :
      (∫ z : ℝ, G z) = weightedMovingHeatGrowth eta c t *
        ((∫ z : ℝ, H2 z) +
          |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi * t)) +
          |eta ^ 2 - c * eta|) := by
    have hadd12 :
        (∫ z : ℝ, H2 z + |c - 2 * eta| * H1 z) =
          (∫ z : ℝ, H2 z) +
            ∫ z : ℝ, |c - 2 * eta| * H1 z :=
      integral_add h2int (h1int.const_mul |c - 2 * eta|)
    have hadd120 :
        (∫ z : ℝ,
            (H2 z + |c - 2 * eta| * H1 z) +
              |eta ^ 2 - c * eta| * H0 z) =
          (∫ z : ℝ, H2 z + |c - 2 * eta| * H1 z) +
            ∫ z : ℝ, |eta ^ 2 - c * eta| * H0 z :=
      integral_add (h2int.add (h1int.const_mul |c - 2 * eta|))
        (h0int.const_mul |eta ^ 2 - c * eta|)
    dsimp only [G]
    rw [integral_const_mul]
    rw [hadd120, hadd12]
    rw [integral_const_mul, integral_const_mul,
      heatKernel_deriv_abs_integral ht,
      heatKernel_integral_eq_one ht, mul_one]
  rw [hG_eval] at hmono
  unfold weightedMovingHeatGeneratorMassBound
  refine hmono.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have h2bound :=
    Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integral_le ht
  linarith
theorem weightedMovingHeatGeneratorL2CLM_norm_le
    {eta c t : ℝ} (ht : 0 < t) :
    ‖weightedMovingHeatGeneratorL2CLM eta c t ht‖ ≤
      weightedMovingHeatGeneratorMass eta c t :=
  (weightedMovingHeatGeneratorSchurData eta c t ht).toCLM_norm_le
/-- On `(0,h]`, the inverse square-root singularity is dominated by the
inverse-time singularity with coefficient `sqrt h`. -/
theorem rpow_neg_half_le_sqrt_mul_rpow_neg_one
    {r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    r ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt h * r ^ (-(1 : ℝ)) := by
  have hr0 : 0 ≤ r := hr.le
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hsqrt : Real.sqrt r ≤ Real.sqrt h := Real.sqrt_le_sqrt hrh
  have hinv0 : 0 ≤ r ^ (-(1 : ℝ)) := Real.rpow_nonneg hr0 _
  have hfactor :
      r ^ (-(1 / 2 : ℝ)) =
        Real.sqrt r * r ^ (-(1 : ℝ)) := by
    calc
      r ^ (-(1 / 2 : ℝ)) =
          r ^ ((1 / 2 : ℝ) + (-(1 : ℝ))) := by congr 1; ring
      _ = r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ)) := by
        rw [Real.rpow_add hr]
      _ = Real.sqrt r * r ^ (-(1 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
  rw [hfactor]
  exact mul_le_mul_of_nonneg_right hsqrt hinv0
/-- On `(0,h]`, a constant is dominated by `h / r`. -/
theorem one_le_mul_rpow_neg_one
    {r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    1 ≤ h * r ^ (-(1 : ℝ)) := by
  rw [Real.rpow_neg_one]
  exact (le_div_iff₀ hr).2 (by simpa using hrh)
theorem weightedMovingHeatGeneratorHorizonConst_nonneg
    {eta c h : ℝ} (hh : 0 ≤ h) :
    0 ≤ weightedMovingHeatGeneratorHorizonConst eta c h := by
  unfold weightedMovingHeatGeneratorHorizonConst
  positivity
/-- The explicit generator mass majorant has the native analytic-semigroup
`r⁻¹` bound on every finite window `(0,h]`. -/
theorem weightedMovingHeatGeneratorMassBound_le_horizon
    {eta c r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    weightedMovingHeatGeneratorMassBound eta c r ≤
      weightedMovingHeatGeneratorHorizonConst eta c h *
        r ^ (-(1 : ℝ)) := by
  have hr0 : 0 ≤ r := hr.le
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hlambda :
      (eta ^ 2 - c * eta) * r ≤ |eta ^ 2 - c * eta| * h := by
    calc
      (eta ^ 2 - c * eta) * r ≤ |eta ^ 2 - c * eta| * r :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hr0
      _ ≤ |eta ^ 2 - c * eta| * h :=
        mul_le_mul_of_nonneg_left hrh (abs_nonneg _)
  have hgrowth :
      weightedMovingHeatGrowth eta c r ≤
        Real.exp (|eta ^ 2 - c * eta| * h) := by
    unfold weightedMovingHeatGrowth
    exact Real.exp_le_exp.mpr hlambda
  have hhalf := rpow_neg_half_le_sqrt_mul_rpow_neg_one hr hrh
  have hone := one_le_mul_rpow_neg_one hr hrh
  have hgradCoeff :
      0 ≤ |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) := by
    positivity
  have hzeroCoeff : 0 ≤ |eta ^ 2 - c * eta| := abs_nonneg _
  have hgrad := mul_le_mul_of_nonneg_left hhalf hgradCoeff
  have hgrad' :
      |c - 2 * eta| *
          ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) ≤
        (|c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi))) *
          (Real.sqrt h * r ^ (-(1 : ℝ))) := by
    simpa only [mul_assoc] using hgrad
  have hzero := mul_le_mul_of_nonneg_left hone hzeroCoeff
  have hzero' :
      |eta ^ 2 - c * eta| ≤
        |eta ^ 2 - c * eta| * (h * r ^ (-(1 : ℝ))) := by
    simpa only [mul_one] using hzero
  have hbracket :
      (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
          |c - 2 * eta| *
            ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
          |eta ^ 2 - c * eta| ≤
        ((5 * Real.sqrt 2 / 2) +
            |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
            |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ)) := by
    calc
      (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta| ≤
          (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            (|c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi))) *
              (Real.sqrt h * r ^ (-(1 : ℝ))) +
            |eta ^ 2 - c * eta| *
              (h * r ^ (-(1 : ℝ))) := by
        exact add_le_add (add_le_add le_rfl hgrad') hzero'
      _ = ((5 * Real.sqrt 2 / 2) +
            |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
            |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ)) := by ring
  have hraw0 :
      0 ≤ (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
          |c - 2 * eta| *
            ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
          |eta ^ 2 - c * eta| := by
    positivity
  unfold weightedMovingHeatGeneratorMassBound
  rw [two_div_sqrt_four_pi_mul_eq_rpow_cauchy hr]
  calc
    weightedMovingHeatGrowth eta c r *
          ((5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta|) ≤
        Real.exp (|eta ^ 2 - c * eta| * h) *
          ((5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta|) :=
      mul_le_mul_of_nonneg_right hgrowth hraw0
    _ ≤ Real.exp (|eta ^ 2 - c * eta| * h) *
          (((5 * Real.sqrt 2 / 2) +
              |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
              |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hbracket (Real.exp_nonneg _)
    _ = weightedMovingHeatGeneratorHorizonConst eta c h *
          r ^ (-(1 : ℝ)) := by
      unfold weightedMovingHeatGeneratorHorizonConst
      ring
/-- Native `r⁻¹` operator-norm input for the abstract generator-cancellation
lemma, now discharged by the concrete conjugated Gaussian kernel. -/
theorem weightedMovingHeatGeneratorL2CLM_norm_le_horizon
    {eta c r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    ‖weightedMovingHeatGeneratorL2CLM eta c r hr‖ ≤
      weightedMovingHeatGeneratorHorizonConst eta c h *
        r ^ (-(1 : ℝ)) := by
  exact (weightedMovingHeatGeneratorL2CLM_norm_le hr).trans
    ((weightedMovingHeatGeneratorMass_le_bound hr).trans
      (weightedMovingHeatGeneratorMassBound_le_horizon hr hrh))
theorem weightedMovingHeatL2Generator_of_pos
    {eta c r : ℝ} (hr : 0 < r) :
    weightedMovingHeatL2Generator eta c r =
      weightedMovingHeatGeneratorL2CLM eta c r hr := by
  simp only [weightedMovingHeatL2Generator, dif_pos hr]
/-- Directly packaged `hA` input for
`generator_holder_remainder_pointwise` and its integral corollaries. -/
theorem weightedMovingHeatL2Generator_norm_le_horizon
    (eta c h : ℝ) :
    ∀ r ∈ Ioc (0 : ℝ) h,
      ‖weightedMovingHeatL2Generator eta c r‖ ≤
        weightedMovingHeatGeneratorHorizonConst eta c h *
          r ^ (-(1 : ℝ)) := by
  intro r hr
  rw [weightedMovingHeatL2Generator_of_pos hr.1]
  exact weightedMovingHeatGeneratorL2CLM_norm_le_horizon hr.1 hr.2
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
/-- Pointwise positive-time derivative of the full weighted moving heat
kernel. -/
theorem weightedMovingHeatFullKernel_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => weightedMovingHeatFullKernel eta c s z)
      (weightedMovingHeatGeneratorBase eta c t
        (z + (c - 2 * eta) * t)) t := by
  let d : ℝ := c - 2 * eta
  let lam : ℝ := eta ^ 2 - c * eta
  let w : ℝ → ℝ := fun s => z + d * s
  let coeff : ℝ → ℝ := fun s => 1 / Real.sqrt (4 * Real.pi * s)
  let arg : ℝ → ℝ := fun s => -(w s) ^ 2 / (4 * s)
  have hw : HasDerivAt w d t := by
    dsimp [w]
    refine ((hasDerivAt_const t z).add ((hasDerivAt_id t).const_mul d)).congr_deriv ?_
    ring
  have hlin : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    refine ((hasDerivAt_id t).const_mul (4 * Real.pi)).congr_deriv ?_
    ring
  have hlin0 : 4 * Real.pi * t ≠ 0 := by positivity
  have hsqrt := hlin.sqrt hlin0
  have hsqrt0 : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
  have hcoeff0 := (hasDerivAt_const t (1 : ℝ)).div hsqrt hsqrt0
  have hcoeff : HasDerivAt coeff
      (-(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) t := by
    dsimp [coeff]
    refine hcoeff0.congr_deriv ?_
    have hsquare : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t :=
      Real.sq_sqrt (by positivity)
    have hsquare' : Real.sqrt (t * 4 * Real.pi) ^ 2 = 4 * Real.pi * t := by
      rw [show t * 4 * Real.pi = 4 * Real.pi * t by ring]
      exact hsquare
    rw [hsquare]
    field_simp
    ring
  have hnum := (hw.pow 2).neg
  have hden : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    refine ((hasDerivAt_id t).const_mul 4).congr_deriv ?_
    ring
  have ht4 : 4 * t ≠ 0 := by positivity
  have harg0 := hnum.div hden ht4
  have harg : HasDerivAt arg
      ((w t) ^ 2 / (4 * t ^ 2) - d * (w t) / (2 * t)) t := by
    dsimp [arg]
    refine harg0.congr_deriv ?_
    dsimp [w]
    norm_num
    field_simp [ne_of_gt ht]
    ring
  have hheat0 := hcoeff.mul harg.exp
  have hheat1 := hheat0.congr_of_eventuallyEq (show
      (fun s => heatKernel s (w s)) =ᶠ[nhds t]
        coeff * fun s => Real.exp (arg s) by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rfl)
  have hheat : HasDerivAt (fun s => heatKernel s (w s))
      (heatKernel t (w t) *
        ((w t) ^ 2 / (4 * t ^ 2) - 1 / (2 * t) - d * (w t) / (2 * t))) t := by
    apply hheat1.congr_deriv
    unfold heatKernel
    dsimp [coeff, arg]
    field_simp [ne_of_gt ht]
    ring
  have hgrowth : HasDerivAt (fun s : ℝ => Real.exp (lam * s))
      (lam * Real.exp (lam * t)) t := by
    simpa [Function.comp_def, mul_comm] using
      ((hasDerivAt_id t).const_mul lam).exp
  have hprod := hgrowth.mul hheat
  dsimp [weightedMovingHeatFullKernel, weightedMovingHeatGeneratorBase,
    weightedMovingHeatGrowth]
  apply hprod.congr_deriv
  dsimp [lam, d, w] at hprod ⊢
  rw [Chemotaxis.IntervalNeumannFullKernel.deriv_deriv_heatKernel ht]
  rw [deriv_heatKernel ht]
  field_simp [ne_of_gt ht]
  ring
/-- The scalar full-kernel difference quotients converge to the generator in
`L¹(ℝ)`. -/
theorem weightedMovingHeatFullKernel_slope_error_L1_tendsto_zero
    {eta c t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun s : ℝ => ∫ z : ℝ,
        |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s -
          weightedMovingHeatGeneratorBase eta c t
            (z + (c - 2 * eta) * t)|)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
  rcases weightedMovingHeatFullGenerator_local_integrable_bound
      (eta := eta) (c := c) ht with ⟨C, hC, hbaseInt, hgenBound⟩
  let G : ℝ → ℝ := fun z =>
    weightedMovingHeatGeneratorBase eta c t
      (z + (c - 2 * eta) * t)
  let base : ℝ → ℝ := fun z =>
    C * Real.exp (-(1 / (24 * t)) * z ^ 2)
  let bound : ℝ → ℝ := fun z => 2 * base z
  let F : ℝ → ℝ → ℝ := fun s z =>
    |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s - G z|
  have htball : t ∈ Metric.ball t (t / 2) :=
    Metric.mem_ball_self (half_pos ht)
  have hFmeas : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      AEStronglyMeasurable (F s) volume := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (half_pos ht))] with s hs
    have hdist := Metric.mem_ball.mp hs
    rw [Real.dist_eq] at hdist
    have hspos : 0 < s := by linarith [(abs_lt.mp hdist).1]
    have hBs : Continuous (weightedMovingHeatFullKernel eta c s) := by
      unfold weightedMovingHeatFullKernel weightedMovingHeatGrowth heatKernel
      fun_prop
    have hBt : Continuous (weightedMovingHeatFullKernel eta c t) := by
      unfold weightedMovingHeatFullKernel weightedMovingHeatGrowth heatKernel
      fun_prop
    have hG : Continuous G := by
      dsimp [G]
      exact (weightedMovingHeatGeneratorBase_continuous
        (eta := eta) (c := c) ht).comp
          (continuous_id.add continuous_const)
    dsimp [F]
    simp only [slope_def_module, smul_eq_mul]
    exact ((continuous_const.mul (hBs.sub hBt)).sub hG).abs.aestronglyMeasurable
  have hboundEventually : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      ∀ᵐ z ∂volume, ‖F s z‖ ≤ bound z := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds t (half_pos ht)),
      self_mem_nhdsWithin] with s hs hsne
    have hst : s ≠ t := by simpa using hsne
    filter_upwards with z
    have hderiv : ∀ q ∈ Metric.ball t (t / 2),
        HasDerivWithinAt
          (fun a => weightedMovingHeatFullKernel eta c a z)
          (weightedMovingHeatGeneratorBase eta c q
            (z + (c - 2 * eta) * q))
          (Metric.ball t (t / 2)) q := by
      intro q hq
      have hdist := Metric.mem_ball.mp hq
      rw [Real.dist_eq] at hdist
      have hqpos : 0 < q := by linarith [(abs_lt.mp hdist).1]
      exact (weightedMovingHeatFullKernel_hasDerivAt
        (eta := eta) (c := c) hqpos z).hasDerivWithinAt
    have hmvt := (convex_ball t (t / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun a => weightedMovingHeatFullKernel eta c a z)
      (f' := fun q => weightedMovingHeatGeneratorBase eta c q
        (z + (c - 2 * eta) * q))
      (C := base z) hderiv
      (fun q hq => by
        rw [Real.norm_eq_abs]
        exact hgenBound q hq z)
      htball hs
    have hslope :
        ‖slope (fun q => weightedMovingHeatFullKernel eta c q z) t s‖ ≤
          base z := by
      have hapos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
        inv_mul_le_iff₀ hapos]
      simpa only [Real.norm_eq_abs, mul_comm] using hmvt
    have hGz : |G z| ≤ base z := by
      dsimp [G, base]
      exact hgenBound t htball z
    dsimp [F, bound]
    rw [abs_abs]
    calc
      |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s - G z| ≤
          |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s| +
            |G z| := abs_sub _ _
      _ ≤ base z + base z := by
        exact add_le_add (by simpa only [Real.norm_eq_abs] using hslope) hGz
      _ = 2 * base z := by ring
  have hboundInt : Integrable bound volume := by
    dsimp [bound, base]
    exact hbaseInt.const_mul 2
  have hlim : ∀ᵐ z ∂volume,
      Tendsto (fun s => F s z) (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    filter_upwards with z
    have hslope := (weightedMovingHeatFullKernel_hasDerivAt
      (eta := eta) (c := c) ht z).tendsto_slope
    have hsub := hslope.sub_const
      (weightedMovingHeatGeneratorBase eta c t
        (z + (c - 2 * eta) * t))
    have habs := hsub.abs
    simpa only [F, G, sub_self, abs_zero] using habs
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := nhdsWithin t ({t}ᶜ))
    (F := F) (f := fun _ : ℝ => (0 : ℝ))
    bound hFmeas hboundEventually hboundInt hlim
  simpa only [F, G, integral_zero] using hDCT
/-- At every positive time, the totalized weighted moving heat family is
differentiable in operator norm and its derivative is the concrete Gaussian
generator. -/
theorem weightedMovingHeatL2Semigroup_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s)
      (weightedMovingHeatL2Generator eta c t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hmass : Tendsto
      (weightedMovingHeatFullKernelSlopeErrorMass eta c t)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    exact (weightedMovingHeatFullKernel_slope_error_L1_tendsto_zero
              (eta := eta) (c := c) ht)
  have hupper : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      ‖slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
          weightedMovingHeatL2Generator eta c t‖ ≤
        weightedMovingHeatFullKernelSlopeErrorMass eta c t s := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (half_pos ht))] with s hsball
    have hdist := Metric.mem_ball.mp hsball
    rw [Real.dist_eq] at hdist
    have hs : 0 < s := by
      linarith [(abs_lt.mp hdist).1]
    let hE := weightedMovingHeatSlopeErrorSchurData eta c t s ht hs
    have hEq :
        slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
            weightedMovingHeatL2Generator eta c t = hE.toCLM := by
      simp only [slope_def_module]
      rw [weightedMovingHeatL2Semigroup_of_pos hs,
        weightedMovingHeatL2Semigroup_of_pos ht,
        weightedMovingHeatL2Generator_of_pos ht]
      exact (weightedMovingHeatSlopeErrorSchurData_toCLM_eq ht hs).symm
    rw [hEq]
    exact hE.toCLM_norm_le
  have herr : Tendsto
      (fun s : ℝ =>
        slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
          weightedMovingHeatL2Generator eta c t)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      hupper hmass
  simpa only [sub_add_cancel, zero_add] using
    herr.add_const (weightedMovingHeatL2Generator eta c t)
/-- Evaluation of the operator-norm derivative gives the positive-time
generator law for every whole-line `L²` datum. -/
theorem weightedMovingHeatL2Semigroup_orbit_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    HasDerivAt
      (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s Z)
      (weightedMovingHeatL2Generator eta c t Z) t := by
  simpa using
    (weightedMovingHeatL2Semigroup_hasDerivAt
      (eta := eta) (c := c) ht).clm_apply (hasDerivAt_const t Z)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- Kernel representative of the `L²` heat-gradient lift. -/
theorem weightedMovingHeatGradientL2CLM_kernel_coe_ae
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    (((weightedMovingHeatGradientL2CLM eta c t ht) Z : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ y : ℝ,
        weightedMovingHeatGradientKernel eta c t x y * Z y := by
  exact (weightedMovingHeatGradientSchurData eta c t ht).toL2Fun_coe_ae Z
/-- Pointwise sharp `L²` smoothing estimate. -/
theorem weightedMovingHeatGradientL2CLM_apply_norm_le
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    ‖(weightedMovingHeatGradientL2CLM eta c t ht) Z‖ ≤
      (weightedMovingHeatGrowth eta c t /
        Real.sqrt (Real.pi * t)) * ‖Z‖ := by
  exact (weightedMovingHeatGradientSchurData eta c t ht).toL2Fun_norm_le Z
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
/-- Positive-time `L²` composition law
`(∂ₓS(r)) S(q) = ∂ₓS(r+q)`. -/
theorem weightedMovingHeatGradientL2CLM_comp_heat
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (weightedMovingHeatGradientL2CLM eta c r hr).comp
        (weightedMovingHeatL2CLM eta c q hq) =
      weightedMovingHeatGradientL2CLM eta c (r + q) (add_pos hr hq) := by
  ext Z
  simp only [ContinuousLinearMap.comp_apply, weightedMovingHeatL2CLM_apply]
  have houter := weightedMovingHeatGradientL2CLM_kernel_coe_ae
    (eta := eta) (c := c) hr (weightedMovingHeatL2Fun eta c q hq Z)
  have hinner := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) hq Z
  have hright := weightedMovingHeatGradientL2CLM_kernel_coe_ae
    (eta := eta) (c := c) (add_pos hr hq) Z
  filter_upwards [houter, hright] with x hxOuter hxRight
  rw [hxOuter, hxRight]
  have hreplace :
      (∫ y : ℝ,
          weightedMovingHeatGradientKernel eta c r x y *
            (((weightedMovingHeatL2Fun eta c q hq Z : WholeLineRealL2) :
              ℝ → ℝ) y)) =
        ∫ y : ℝ,
          weightedMovingHeatGradientKernel eta c r x y *
            weightedMovingHeatEta eta c q (Z : ℝ → ℝ) y := by
    apply integral_congr_ae
    filter_upwards [hinner] with y hy
    rw [hy]
  rw [hreplace]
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
  rw [show
      weightedMovingHeatGrowth eta c q *
          (∫ z : ℝ, ∫ y : ℝ, J (y, z)) =
        ∫ z : ℝ,
          weightedMovingHeatGradientKernel eta c (r + q) x z * Z z by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp [J]
    rw [integral_mul_const, ← mul_assoc,
      weightedMovingHeatGradientKernel_convolution_add hr hq]]
theorem weightedMovingHeatL2Gradient_of_pos
    {eta c r : ℝ} (hr : 0 < r) :
    weightedMovingHeatL2Gradient eta c r =
      weightedMovingHeatGradientL2CLM eta c r hr := by
  simp only [weightedMovingHeatL2Gradient, dif_pos hr]
/-- Totalized composition law at a nonnegative later heat time. -/
theorem weightedMovingHeatL2Gradient_comp_semigroup_add
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) :
    (weightedMovingHeatL2Gradient eta c r).comp
        (weightedMovingHeatL2Semigroup eta c q) =
      weightedMovingHeatL2Gradient eta c (r + q) := by
  rcases hq.eq_or_lt with hq0 | hq
  · subst q
    rw [weightedMovingHeatL2Semigroup_zero, add_zero]
    ext Z
    rfl
  · rw [weightedMovingHeatL2Gradient_of_pos hr,
      weightedMovingHeatL2Semigroup_of_pos hq,
      weightedMovingHeatL2Gradient_of_pos (add_pos hr hq)]
    exact weightedMovingHeatGradientL2CLM_comp_heat hr hq
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- On a positive lag interval, the weighted heat orbit is Lipschitz in time
with the expected inverse distance from the zero-lag face. -/
theorem weightedMovingHeatL2Semigroup_sub_norm_le_of_positive_lag
    {eta c H r h : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) (hrhH : r + h ≤ H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Semigroup eta c (r + h) Z -
        weightedMovingHeatL2Semigroup eta c r Z‖ ≤
      (weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹ * ‖Z‖) * h := by
  have hH : 0 ≤ H := hr.le.trans (le_add_of_nonneg_right hh) |>.trans hrhH
  have hsegPos : ∀ q ∈ Set.Icc r (r + h), 0 < q := by
    intro q hq
    exact hr.trans_le hq.1
  have hderiv : ∀ q ∈ Set.Icc r (r + h),
      HasDerivWithinAt
        (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s Z)
        (weightedMovingHeatL2Generator eta c q Z)
        (Set.Icc r (r + h)) q := by
    intro q hq
    exact (weightedMovingHeatL2Semigroup_orbit_hasDerivAt
      (eta := eta) (c := c) (hsegPos q hq) Z).hasDerivWithinAt
  have hbound : ∀ q ∈ Set.Icc r (r + h),
      ‖weightedMovingHeatL2Generator eta c q Z‖ ≤
        weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹ * ‖Z‖ := by
    intro q hq
    have hqH : q ≤ H := hq.2.trans hrhH
    have hop := weightedMovingHeatL2Generator_norm_le_horizon eta c H q
      ⟨hsegPos q hq, hqH⟩
    have hmap : ‖weightedMovingHeatL2Generator eta c q Z‖ ≤
        ‖weightedMovingHeatL2Generator eta c q‖ * ‖Z‖ :=
      ContinuousLinearMap.le_opNorm _ Z
    have hinv : q ^ (-(1 : ℝ)) ≤ r⁻¹ := by
      rw [Real.rpow_neg_one]
      simpa only [one_div] using one_div_le_one_div_of_le hr hq.1
    calc
      ‖weightedMovingHeatL2Generator eta c q Z‖ ≤
          ‖weightedMovingHeatL2Generator eta c q‖ * ‖Z‖ := hmap
      _ ≤ (weightedMovingHeatGeneratorHorizonConst eta c H *
            q ^ (-(1 : ℝ))) * ‖Z‖ := by
        exact mul_le_mul_of_nonneg_right hop (norm_nonneg Z)
      _ ≤ (weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹) *
            ‖Z‖ := by
        gcongr
        exact weightedMovingHeatGeneratorHorizonConst_nonneg hH
      _ = weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹ * ‖Z‖ :=
        rfl
  have hmvt := (convex_Icc r (r + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr (le_add_of_nonneg_right hh))
      (right_mem_Icc.mpr (le_add_of_nonneg_right hh))
  simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh] using hmvt
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- On a finite nonnegative lag window, the concrete weighted heat growth is
bounded by one explicit exponential constant. -/
theorem weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc
    {eta c H lag : ℝ}
    (hlag : lag ∈ Set.Icc (0 : ℝ) H) :
    weightedMovingHeatGrowth eta c lag ≤
      Real.exp (|eta ^ 2 - c * eta| * H) := by
  unfold weightedMovingHeatGrowth
  apply Real.exp_le_exp.mpr
  calc
    (eta ^ 2 - c * eta) * lag ≤
        |eta ^ 2 - c * eta| * lag := by
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hlag.1
    _ ≤ |eta ^ 2 - c * eta| * H := by
      exact mul_le_mul_of_nonneg_left hlag.2 (abs_nonneg _)
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- Apply-level positive-lag time modulus for the first spatial heat
derivative. -/
theorem weightedMovingHeatL2Gradient_sub_apply_norm_le_of_positive_lag
    {eta c H r h : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) (hrhH : r + h ≤ H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Gradient eta c (r + h) Z -
        weightedMovingHeatL2Gradient eta c r Z‖ ≤
      (weightedMovingHeatGrowth eta c (r / 2) /
          Real.sqrt (Real.pi * (r / 2)) *
        weightedMovingHeatGeneratorHorizonConst eta c H *
          (r / 2)⁻¹ * h) * ‖Z‖ := by
  have hrs : 0 < r / 2 := by linarith
  have hq0 : 0 ≤ r / 2 := hrs.le
  have hqh0 : 0 ≤ r / 2 + h := add_nonneg hq0 hh
  have hsum0 : r / 2 + r / 2 = r := by ring
  have hsumh : r / 2 + (r / 2 + h) = r + h := by ring
  have hcomp0 := congrArg
    (fun A : WholeLineRealL2 →L[ℝ] WholeLineRealL2 => A Z)
    (weightedMovingHeatL2Gradient_comp_semigroup_add
      (eta := eta) (c := c) hrs hq0)
  have hcomph := congrArg
    (fun A : WholeLineRealL2 →L[ℝ] WholeLineRealL2 => A Z)
    (weightedMovingHeatL2Gradient_comp_semigroup_add
      (eta := eta) (c := c) hrs hqh0)
  have hrep0 :
      weightedMovingHeatL2Gradient eta c (r / 2)
          (weightedMovingHeatL2Semigroup eta c (r / 2) Z) =
        weightedMovingHeatL2Gradient eta c r Z := by
    simpa only [ContinuousLinearMap.comp_apply, hsum0] using hcomp0
  have hreph :
      weightedMovingHeatL2Gradient eta c (r / 2)
          (weightedMovingHeatL2Semigroup eta c (r / 2 + h) Z) =
        weightedMovingHeatL2Gradient eta c (r + h) Z := by
    simpa only [ContinuousLinearMap.comp_apply, hsumh] using hcomph
  rw [← hreph, ← hrep0, ← map_sub]
  have hsemi := weightedMovingHeatL2Semigroup_sub_norm_le_of_positive_lag
    (eta := eta) (c := c) (H := H) hrs hh
      (by linarith : r / 2 + h ≤ H) Z
  rw [weightedMovingHeatL2Gradient_of_pos hrs]
  calc
    ‖weightedMovingHeatGradientL2CLM eta c (r / 2) hrs
        (weightedMovingHeatL2Semigroup eta c (r / 2 + h) Z -
          weightedMovingHeatL2Semigroup eta c (r / 2) Z)‖ ≤
        (weightedMovingHeatGrowth eta c (r / 2) /
            Real.sqrt (Real.pi * (r / 2))) *
          ‖weightedMovingHeatL2Semigroup eta c (r / 2 + h) Z -
            weightedMovingHeatL2Semigroup eta c (r / 2) Z‖ :=
      weightedMovingHeatGradientL2CLM_apply_norm_le hrs _
    _ ≤ (weightedMovingHeatGrowth eta c (r / 2) /
            Real.sqrt (Real.pi * (r / 2))) *
          ((weightedMovingHeatGeneratorHorizonConst eta c H *
            (r / 2)⁻¹ * ‖Z‖) * h) :=
      mul_le_mul_of_nonneg_left hsemi
        (weightedMovingHeatGradientMass_nonneg hrs)
    _ = _ := by ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A constant pointwise norm bound gives the sharp interval-length bound
for a Bochner interval integral. -/
theorem intervalIntegral_norm_le_const_mul_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b C : ℝ} (hab : a ≤ b) {G : ℝ → E}
    (hG : ∀ q ∈ Set.Icc a b, ‖G q‖ ≤ C) :
    ‖∫ q in a..b, G q‖ ≤ C * (b - a) := by
  have hraw := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := G) (C := C) (a := a) (b := b) (fun q hq => by
      apply hG q
      rw [Set.uIoc_of_le hab] at hq
      exact ⟨hq.1.le, hq.2⟩)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hraw
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeatGradientHorizonConst_nonneg
    (eta c H : ℝ) :
    0 ≤ weightedMovingHeatGradientHorizonConst eta c H := by
  unfold weightedMovingHeatGradientHorizonConst
  positivity
theorem weightedMovingHeatGradientTimeHorizonConst_nonneg
    {eta c H : ℝ} (hH : 0 ≤ H) :
    0 ≤ weightedMovingHeatGradientTimeHorizonConst eta c H := by
  unfold weightedMovingHeatGradientTimeHorizonConst
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (weightedMovingHeatGradientHorizonConst_nonneg eta c H)
        (weightedMovingHeatGeneratorHorizonConst_nonneg hH))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _))
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)
theorem weightedMovingHeatGradientMass_le_horizon_rpow_neg_half
    {eta c H r : ℝ} (hr : 0 < r) (hrH : r ≤ H) :
    weightedMovingHeatGrowth eta c r / Real.sqrt (Real.pi * r) ≤
      weightedMovingHeatGradientHorizonConst eta c H *
        r ^ (-(1 / 2 : ℝ)) := by
  have hgrowth : weightedMovingHeatGrowth eta c r ≤
      Real.exp (|eta ^ 2 - c * eta| * H) :=
    weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc ⟨hr.le, hrH⟩
  have hsqrtPi : 0 < Real.sqrt Real.pi :=
    Real.sqrt_pos.mpr Real.pi_pos
  have hsqrtR : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  calc
    weightedMovingHeatGrowth eta c r / Real.sqrt (Real.pi * r) ≤
        Real.exp (|eta ^ 2 - c * eta| * H) /
          Real.sqrt (Real.pi * r) := by gcongr
    _ = (Real.exp (|eta ^ 2 - c * eta| * H) / Real.sqrt Real.pi) *
          r ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul Real.pi_pos.le,
        Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
      field_simp [ne_of_gt hsqrtPi, ne_of_gt hsqrtR]
    _ = weightedMovingHeatGradientHorizonConst eta c H *
          r ^ (-(1 / 2 : ℝ)) := rfl
/-- Horizon-uniform `r^(-1/2)` bound for the totalized heat gradient. -/
theorem weightedMovingHeatL2Gradient_apply_norm_le_rpow_neg_half
    {eta c H r : ℝ} (hr0 : 0 ≤ r) (hrH : r ≤ H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Gradient eta c r Z‖ ≤
      weightedMovingHeatGradientHorizonConst eta c H *
        r ^ (-(1 / 2 : ℝ)) * ‖Z‖ := by
  rcases hr0.eq_or_lt with hzero | hr
  · rw [← hzero, weightedMovingHeatL2Gradient_zero,
      _root_.zero_apply, norm_zero]
    exact mul_nonneg
      (mul_nonneg
        (weightedMovingHeatGradientHorizonConst_nonneg eta c H)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0) _))
      (norm_nonneg Z)
  · rw [weightedMovingHeatL2Gradient_of_pos hr]
    have hraw := weightedMovingHeatGradientL2CLM_apply_norm_le
      (eta := eta) (c := c) hr Z
    have hgrowth : weightedMovingHeatGrowth eta c r ≤
        Real.exp (|eta ^ 2 - c * eta| * H) :=
      weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc ⟨hr.le, hrH⟩
    have hsqrtPi : 0 < Real.sqrt Real.pi :=
      Real.sqrt_pos.mpr Real.pi_pos
    have hsqrtR : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    calc
      ‖weightedMovingHeatGradientL2CLM eta c r hr Z‖ ≤
          (weightedMovingHeatGrowth eta c r /
            Real.sqrt (Real.pi * r)) * ‖Z‖ := hraw
      _ = (weightedMovingHeatGrowth eta c r / Real.sqrt Real.pi) *
            r ^ (-(1 / 2 : ℝ)) * ‖Z‖ := by
        rw [Real.sqrt_mul Real.pi_pos.le,
          Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
        field_simp [ne_of_gt hsqrtPi, ne_of_gt hsqrtR]
      _ ≤ (Real.exp (|eta ^ 2 - c * eta| * H) / Real.sqrt Real.pi) *
            r ^ (-(1 / 2 : ℝ)) * ‖Z‖ := by
        gcongr
      _ = weightedMovingHeatGradientHorizonConst eta c H *
            r ^ (-(1 / 2 : ℝ)) * ‖Z‖ := rfl
/-- Horizon-uniform positive-lag time modulus in the native
`h * r^(-3/2)` form. -/
theorem weightedMovingHeatL2Gradient_sub_apply_norm_le_rpow_neg_three_half
    {eta c H r h : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) (hrhH : r + h ≤ H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Gradient eta c (r + h) Z -
        weightedMovingHeatL2Gradient eta c r Z‖ ≤
      weightedMovingHeatGradientTimeHorizonConst eta c H * h *
        r ^ (-(3 / 2 : ℝ)) * ‖Z‖ := by
  have hrs : 0 < r / 2 := by linarith
  have hH : 0 ≤ H := hr.le.trans (le_add_of_nonneg_right hh) |>.trans hrhH
  have hrsH : r / 2 ≤ H := by linarith
  have hmass := weightedMovingHeatGradientMass_le_horizon_rpow_neg_half
    (eta := eta) (c := c) hrs hrsH
  have hraw :=
    weightedMovingHeatL2Gradient_sub_apply_norm_le_of_positive_lag
      (eta := eta) (c := c) hr hh hrhH Z
  have hgen : 0 ≤ weightedMovingHeatGeneratorHorizonConst eta c H :=
    weightedMovingHeatGeneratorHorizonConst_nonneg hH
  have hinv : 0 ≤ (r / 2)⁻¹ := inv_nonneg.mpr hrs.le
  have hhalf :
      (r / 2) ^ (-(1 / 2 : ℝ)) =
        (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) *
          r ^ (-(1 / 2 : ℝ)) := by
    rw [show r / 2 = (1 / 2 : ℝ) * r by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.le]
  have hone :
      (r / 2) ^ (-(1 : ℝ)) =
        (1 / 2 : ℝ) ^ (-(1 : ℝ)) * r ^ (-(1 : ℝ)) := by
    rw [show r / 2 = (1 / 2 : ℝ) * r by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.le]
  have hcombine :
      r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 : ℝ)) =
        r ^ (-(3 / 2 : ℝ)) := by
    calc
      r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 : ℝ)) =
          r ^ (-(1 / 2 : ℝ) + -(1 : ℝ)) :=
        (Real.rpow_add hr _ _).symm
      _ = r ^ (-(3 / 2 : ℝ)) := by congr 1; ring
  calc
    ‖weightedMovingHeatL2Gradient eta c (r + h) Z -
        weightedMovingHeatL2Gradient eta c r Z‖ ≤
        (weightedMovingHeatGrowth eta c (r / 2) /
            Real.sqrt (Real.pi * (r / 2)) *
          weightedMovingHeatGeneratorHorizonConst eta c H *
            (r / 2)⁻¹ * h) * ‖Z‖ := hraw
    _ ≤ ((weightedMovingHeatGradientHorizonConst eta c H *
            (r / 2) ^ (-(1 / 2 : ℝ))) *
          weightedMovingHeatGeneratorHorizonConst eta c H *
            (r / 2)⁻¹ * h) * ‖Z‖ := by
      gcongr
    _ = weightedMovingHeatGradientTimeHorizonConst eta c H * h *
          r ^ (-(3 / 2 : ℝ)) * ‖Z‖ := by
      rw [show (r / 2)⁻¹ = (r / 2) ^ (-(1 : ℝ)) by
        exact (Real.rpow_neg_one (r / 2)).symm,
        hhalf, hone]
      calc
        ((weightedMovingHeatGradientHorizonConst eta c H *
                ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) *
                  r ^ (-(1 / 2 : ℝ)))) *
              weightedMovingHeatGeneratorHorizonConst eta c H *
                ((1 / 2 : ℝ) ^ (-(1 : ℝ)) *
                  r ^ (-(1 : ℝ))) * h) * ‖Z‖ =
            weightedMovingHeatGradientTimeHorizonConst eta c H * h *
              (r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 : ℝ))) * ‖Z‖ := by
          unfold weightedMovingHeatGradientTimeHorizonConst
          ring
        _ = _ := by rw [hcombine]
/-- Exact mass of a translated inverse-square-root singularity. -/
theorem intervalIntegral_sub_rpow_neg_half_eq_two_sqrt
    {a b : ℝ} (hab : a ≤ b) :
    (∫ q in a..b, (b - q) ^ (-(1 / 2 : ℝ))) =
      2 * Real.sqrt (b - a) := by
  rw [intervalIntegral.integral_comp_sub_left
    (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) b]
  rw [sub_self]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  rw [show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by ring,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero,
    show (b - a) ^ (1 / 2 : ℝ) = Real.sqrt (b - a) by
      exact (Real.sqrt_eq_rpow (b - a)).symm]
  ring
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
/-- The far-history `r^(-3/2)` mass is controlled by its lower lag. -/
theorem intervalIntegral_sub_rpow_neg_three_half_le
    {a s h : ℝ} (hh : 0 < h) (ham : a ≤ s - h) :
    (∫ q in a..s - h, (s - q) ^ (-(3 / 2 : ℝ))) ≤
      2 * h ^ (-(1 / 2 : ℝ)) := by
  have hupper : 0 < s - a := by linarith
  rw [intervalIntegral.integral_comp_sub_left
    (fun r : ℝ => r ^ (-(3 / 2 : ℝ))) s]
  have hzero : (0 : ℝ) ∉ Set.uIcc h (s - a) := by
    intro hz
    rw [Set.mem_uIcc] at hz
    rcases hz with hz | hz <;> linarith
  rw [show s - (s - h) = h by ring]
  rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
  rw [show (-(3 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) by ring]
  have hup : 0 ≤ (s - a) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg hupper.le _
  nlinarith
/-- The far-history `r^(-3/2)` profile is integrable away from zero lag. -/
theorem intervalIntegrable_sub_rpow_neg_three_half_far
    {a s h : ℝ} (hh : 0 < h) (ham : a ≤ s - h) :
    IntervalIntegrable (fun q : ℝ => (s - q) ^ (-(3 / 2 : ℝ)))
      volume a (s - h) := by
  have hupper : 0 < s - a := by linarith
  have hzero : (0 : ℝ) ∉ Set.uIcc h (s - a) := by
    intro hz
    rw [Set.mem_uIcc] at hz
    rcases hz with hz | hz <;> linarith
  have hbase : IntervalIntegrable
      (fun r : ℝ => r ^ (-(3 / 2 : ℝ))) volume h (s - a) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)
  have hcomp := (hbase.comp_sub_left s).symm
  simpa only [sub_sub_cancel] using hcomp
theorem mul_rpow_neg_half_eq_sqrt {h : ℝ} (hh : 0 < h) :
    h * h ^ (-(1 / 2 : ℝ)) = Real.sqrt h := by
  rw [Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow]
  have hn : Real.sqrt h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hh)
  have hs : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  calc
    h * (Real.sqrt h)⁻¹ =
        (Real.sqrt h * Real.sqrt h) * (Real.sqrt h)⁻¹ := by rw [hs]
    _ = Real.sqrt h := by field_simp
/-- Bochner integration of a translated inverse-square-root majorant. -/
theorem wholeLineRealL2_intervalIntegral_norm_le_sub_rpow_neg_half
    {a b C : ℝ} (hab : a ≤ b)
    {Z : ℝ → WholeLineRealL2}
    (hZ : IntervalIntegrable Z volume a b)
    (hmajor : ∀ q ∈ Set.Icc a b,
      ‖Z q‖ ≤ C * (b - q) ^ (-(1 / 2 : ℝ))) :
    ‖∫ q in a..b, Z q‖ ≤ 2 * C * Real.sqrt (b - a) := by
  let g : ℝ → ℝ := fun q => C * (b - q) ^ (-(1 / 2 : ℝ))
  have hg : IntervalIntegrable g volume a b :=
    (intervalIntegrable_sub_rpow_neg_half_between a b).const_mul C
  have hbound := wholeLineRealL2_intervalIntegral_norm_le_of_majorant
    hab hZ hg hmajor
  calc
    ‖∫ q in a..b, Z q‖ ≤ ∫ q in a..b, g q := hbound
    _ = C * (∫ q in a..b, (b - q) ^ (-(1 / 2 : ℝ))) := by
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul]
    _ = 2 * C * Real.sqrt (b - a) := by
      rw [intervalIntegral_sub_rpow_neg_half_eq_two_sqrt hab]
      ring
/-- Bochner integration of the far-history `r^(-3/2)` majorant. -/
theorem wholeLineRealL2_intervalIntegral_norm_le_sub_rpow_neg_three_half
    {a s h C : ℝ} (hh : 0 < h) (ham : a ≤ s - h) (hC : 0 ≤ C)
    {Z : ℝ → WholeLineRealL2}
    (hZ : IntervalIntegrable Z volume a (s - h))
    (hmajor : ∀ q ∈ Set.Icc a (s - h),
      ‖Z q‖ ≤ C * (s - q) ^ (-(3 / 2 : ℝ))) :
    ‖∫ q in a..s - h, Z q‖ ≤
      2 * C * h ^ (-(1 / 2 : ℝ)) := by
  let g : ℝ → ℝ := fun q => C * (s - q) ^ (-(3 / 2 : ℝ))
  have hg : IntervalIntegrable g volume a (s - h) :=
    (intervalIntegrable_sub_rpow_neg_three_half_far hh ham).const_mul C
  have hbound := wholeLineRealL2_intervalIntegral_norm_le_of_majorant
    ham hZ hg hmajor
  calc
    ‖∫ q in a..s - h, Z q‖ ≤ ∫ q in a..s - h, g q := hbound
    _ = C * (∫ q in a..s - h,
        (s - q) ^ (-(3 / 2 : ℝ))) := by
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul]
    _ ≤ C * (2 * h ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral_sub_rpow_neg_three_half_le hh ham) hC
    _ = 2 * C * h ^ (-(1 / 2 : ℝ)) := by ring
end Chemotaxis.Paper1
end
end

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {eta c a R s t K : ℝ}
    (haR : a < R) (hK : 0 ≤ K)
    (has : a ≤ s) (hst : s ≤ t) (htR : t ≤ R)
    (hstep : 0 < t - s) (hfar : a ≤ s - (t - s))
    {F : ℝ → WholeLineRealL2}
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hTint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (t - q) (F q))
      volume a t)
    (hSint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (s - q) (F q))
      volume a s) :
    ‖(∫ q in a..t,
          weightedMovingHeatL2Gradient eta c (t - q) (F q)) -
        ∫ q in a..s,
          weightedMovingHeatL2Gradient eta c (s - q) (F q)‖ ≤
      (5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K +
        2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K) *
        Real.sqrt (t - s) := by
  let h : ℝ := t - s
  let m : ℝ := s - h
  let A : ℝ := weightedMovingHeatGradientHorizonConst eta c (R - a)
  let B : ℝ := weightedMovingHeatGradientTimeHorizonConst eta c (R - a)
  let Tfun : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Gradient eta c (t - q) (F q)
  let Sfun : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Gradient eta c (s - q) (F q)
  let Old : ℝ → WholeLineRealL2 := fun q => Tfun q - Sfun q
  have hat : a ≤ t := has.trans hst
  have haRle : a ≤ R := haR.le
  have hsR : s ≤ R := hst.trans htR
  have hH : 0 ≤ R - a := sub_nonneg.mpr haRle
  have hpos : 0 < h := by simpa only [h] using hstep
  have ham : a ≤ m := by simpa only [m, h] using hfar
  have hms : m ≤ s := sub_le_self _ hpos.le
  have hA : 0 ≤ A := by
    exact weightedMovingHeatGradientHorizonConst_nonneg eta c (R - a)
  have hB : 0 ≤ B := by
    exact weightedMovingHeatGradientTimeHorizonConst_nonneg hH
  have hT_as : IntervalIntegrable Tfun volume a s := by
    apply hTint.mono_set
    rw [Set.uIcc_of_le hat, Set.uIcc_of_le has]
    exact Set.Icc_subset_Icc_right hst
  have hT_st : IntervalIntegrable Tfun volume s t := by
    apply hTint.mono_set
    rw [Set.uIcc_of_le hat, Set.uIcc_of_le hst]
    exact Set.Icc_subset_Icc_left has
  have hT_ms : IntervalIntegrable Tfun volume m s := by
    apply hT_as.mono_set
    rw [Set.uIcc_of_le has, Set.uIcc_of_le hms]
    exact Set.Icc_subset_Icc_left ham
  have hS_ms : IntervalIntegrable Sfun volume m s := by
    apply hSint.mono_set
    rw [Set.uIcc_of_le has, Set.uIcc_of_le hms]
    exact Set.Icc_subset_Icc_left ham
  have hOld : IntervalIntegrable Old volume a s := hT_as.sub hSint
  have hOld_far : IntervalIntegrable Old volume a m := by
    apply hOld.mono_set
    rw [Set.uIcc_of_le has, Set.uIcc_of_le ham]
    exact Set.Icc_subset_Icc_right hms
  have hOld_near : IntervalIntegrable Old volume m s := hT_ms.sub hS_ms
  have hdecomp :
      (∫ q in a..t, Tfun q) - ∫ q in a..s, Sfun q =
        ((∫ q in a..m, Old q) + ∫ q in m..s, Old q) +
          ∫ q in s..t, Tfun q := by
    have hTsplit :=
      intervalIntegral.integral_add_adjacent_intervals hT_as hT_st
    have hOldSplit :=
      intervalIntegral.integral_add_adjacent_intervals hOld_far hOld_near
    rw [← hTsplit, hOldSplit,
      intervalIntegral.integral_sub hT_as hSint]
    abel
  have hnew_point : ∀ q ∈ Set.Icc s t,
      ‖Tfun q‖ ≤ A * K * (t - q) ^ (-(1 / 2 : ℝ)) := by
    intro q hq
    have hqmem : q ∈ Set.Icc a R :=
      ⟨has.trans hq.1, hq.2.trans htR⟩
    have hlag0 : 0 ≤ t - q := sub_nonneg.mpr hq.2
    have hlagH : t - q ≤ R - a := by linarith [hqmem.1, htR]
    calc
      ‖Tfun q‖ ≤ A * (t - q) ^ (-(1 / 2 : ℝ)) * ‖F q‖ := by
        dsimp only [Tfun, A]
        exact weightedMovingHeatL2Gradient_apply_norm_le_rpow_neg_half
          hlag0 hlagH (F q)
      _ ≤ A * (t - q) ^ (-(1 / 2 : ℝ)) * K := by
        exact mul_le_mul_of_nonneg_left (hF q hqmem)
          (mul_nonneg hA (Real.rpow_nonneg hlag0 _))
      _ = A * K * (t - q) ^ (-(1 / 2 : ℝ)) := by ring
  have hnew_bound :
      ‖∫ q in s..t, Tfun q‖ ≤ 2 * A * K * Real.sqrt h := by
    have hraw := wholeLineRealL2_intervalIntegral_norm_le_sub_rpow_neg_half
      hst hT_st hnew_point
    simpa only [h, mul_assoc] using hraw
  have hTnear_point : ∀ q ∈ Set.Icc m s,
      ‖Tfun q‖ ≤ A * h ^ (-(1 / 2 : ℝ)) * K := by
    intro q hq
    have hqmem : q ∈ Set.Icc a R :=
      ⟨ham.trans hq.1, hq.2.trans hsR⟩
    have hlag0 : 0 < t - q := by
      have : h ≤ t - q := by dsimp only [h]; linarith [hq.2]
      exact hpos.trans_le this
    have hlagH : t - q ≤ R - a := by linarith [hqmem.1, htR]
    have hpow : (t - q) ^ (-(1 / 2 : ℝ)) ≤
        h ^ (-(1 / 2 : ℝ)) := by
      apply Real.rpow_le_rpow_of_nonpos hpos
      · dsimp only [h]
        linarith [hq.2]
      · norm_num
    calc
      ‖Tfun q‖ ≤ A * (t - q) ^ (-(1 / 2 : ℝ)) * ‖F q‖ := by
        dsimp only [Tfun, A]
        exact weightedMovingHeatL2Gradient_apply_norm_le_rpow_neg_half
          hlag0.le hlagH (F q)
      _ ≤ A * h ^ (-(1 / 2 : ℝ)) * ‖F q‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hA) (norm_nonneg _)
      _ ≤ A * h ^ (-(1 / 2 : ℝ)) * K := by
        exact mul_le_mul_of_nonneg_left (hF q hqmem)
          (mul_nonneg hA (Real.rpow_nonneg hpos.le _))
  have hTnear_bound :
      ‖∫ q in m..s, Tfun q‖ ≤ A * K * Real.sqrt h := by
    have hraw := intervalIntegral_norm_le_const_mul_sub hms hTnear_point
    calc
      ‖∫ q in m..s, Tfun q‖ ≤
          (A * h ^ (-(1 / 2 : ℝ)) * K) * (s - m) := hraw
      _ = A * K * Real.sqrt h := by
        rw [show s - m = h by dsimp only [m]; ring,
          ← mul_rpow_neg_half_eq_sqrt hpos]
        ring
  have hSnear_point : ∀ q ∈ Set.Icc m s,
      ‖Sfun q‖ ≤ A * K * (s - q) ^ (-(1 / 2 : ℝ)) := by
    intro q hq
    have hqmem : q ∈ Set.Icc a R :=
      ⟨ham.trans hq.1, hq.2.trans hsR⟩
    have hlag0 : 0 ≤ s - q := sub_nonneg.mpr hq.2
    have hlagH : s - q ≤ R - a := by linarith [hqmem.1, hsR]
    calc
      ‖Sfun q‖ ≤ A * (s - q) ^ (-(1 / 2 : ℝ)) * ‖F q‖ := by
        dsimp only [Sfun, A]
        exact weightedMovingHeatL2Gradient_apply_norm_le_rpow_neg_half
          hlag0 hlagH (F q)
      _ ≤ A * (s - q) ^ (-(1 / 2 : ℝ)) * K := by
        exact mul_le_mul_of_nonneg_left (hF q hqmem)
          (mul_nonneg hA (Real.rpow_nonneg hlag0 _))
      _ = A * K * (s - q) ^ (-(1 / 2 : ℝ)) := by ring
  have hSnear_bound :
      ‖∫ q in m..s, Sfun q‖ ≤ 2 * A * K * Real.sqrt h := by
    have hraw := wholeLineRealL2_intervalIntegral_norm_le_sub_rpow_neg_half
      hms hS_ms hSnear_point
    simpa only [show s - m = h by dsimp only [m]; ring, mul_assoc] using hraw
  have hnear_bound :
      ‖∫ q in m..s, Old q‖ ≤ 3 * A * K * Real.sqrt h := by
    rw [intervalIntegral.integral_sub hT_ms hS_ms]
    calc
      ‖(∫ q in m..s, Tfun q) - ∫ q in m..s, Sfun q‖ ≤
          ‖∫ q in m..s, Tfun q‖ + ‖∫ q in m..s, Sfun q‖ :=
        norm_sub_le _ _
      _ ≤ A * K * Real.sqrt h + 2 * A * K * Real.sqrt h :=
        add_le_add hTnear_bound hSnear_bound
      _ = 3 * A * K * Real.sqrt h := by ring
  have hfar_point : ∀ q ∈ Set.Icc a m,
      ‖Old q‖ ≤ B * K * h * (s - q) ^ (-(3 / 2 : ℝ)) := by
    intro q hq
    have hr : 0 < s - q := by
      have : h ≤ s - q := by dsimp only [m] at hq; linarith [hq.2]
      exact hpos.trans_le this
    have hrH : (s - q) + h ≤ R - a := by
      dsimp only [h]
      linarith [hq.1, htR]
    have hqmem : q ∈ Set.Icc a R :=
      ⟨hq.1, hq.2.trans (hms.trans hsR)⟩
    have hgrad :=
      weightedMovingHeatL2Gradient_sub_apply_norm_le_rpow_neg_three_half
        (eta := eta) (c := c) hr hpos.le hrH (F q)
    calc
      ‖Old q‖ =
          ‖weightedMovingHeatL2Gradient eta c ((s - q) + h) (F q) -
            weightedMovingHeatL2Gradient eta c (s - q) (F q)‖ := by
        dsimp only [Old, Tfun, Sfun, h]
        congr 3
        ring_nf
      _ ≤ B * h * (s - q) ^ (-(3 / 2 : ℝ)) * ‖F q‖ := by
        simpa only [B] using hgrad
      _ ≤ B * h * (s - q) ^ (-(3 / 2 : ℝ)) * K := by
        exact mul_le_mul_of_nonneg_left (hF q hqmem)
          (mul_nonneg
            (mul_nonneg hB hpos.le)
            (Real.rpow_nonneg hr.le _))
      _ = B * K * h * (s - q) ^ (-(3 / 2 : ℝ)) := by ring
  have hfar_bound :
      ‖∫ q in a..m, Old q‖ ≤ 2 * B * K * Real.sqrt h := by
    have hC : 0 ≤ B * K * h :=
      mul_nonneg (mul_nonneg hB hK) hpos.le
    have hraw :=
      wholeLineRealL2_intervalIntegral_norm_le_sub_rpow_neg_three_half
        hpos ham hC hOld_far hfar_point
    calc
      ‖∫ q in a..m, Old q‖ ≤
          2 * (B * K * h) * h ^ (-(1 / 2 : ℝ)) := by
        simpa only [m] using hraw
      _ = 2 * B * K * Real.sqrt h := by
        rw [show 2 * (B * K * h) * h ^ (-(1 / 2 : ℝ)) =
            2 * B * K * (h * h ^ (-(1 / 2 : ℝ))) by ring,
          mul_rpow_neg_half_eq_sqrt hpos]
  rw [show
      (∫ q in a..t,
          weightedMovingHeatL2Gradient eta c (t - q) (F q)) -
        ∫ q in a..s,
          weightedMovingHeatL2Gradient eta c (s - q) (F q) =
        (∫ q in a..t, Tfun q) - ∫ q in a..s, Sfun q by rfl,
    hdecomp]
  calc
    ‖((∫ q in a..m, Old q) + ∫ q in m..s, Old q) +
        ∫ q in s..t, Tfun q‖ ≤
      (‖∫ q in a..m, Old q‖ + ‖∫ q in m..s, Old q‖) +
          ‖∫ q in s..t, Tfun q‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * B * K * Real.sqrt h + 3 * A * K * Real.sqrt h) +
          2 * A * K * Real.sqrt h :=
      add_le_add (add_le_add hfar_bound hnear_bound) hnew_bound
    _ = (5 * weightedMovingHeatGradientHorizonConst eta c (R - a) * K +
          2 * weightedMovingHeatGradientTimeHorizonConst eta c (R - a) * K) *
        Real.sqrt (t - s) := by
      dsimp only [A, B, h]
      ring
