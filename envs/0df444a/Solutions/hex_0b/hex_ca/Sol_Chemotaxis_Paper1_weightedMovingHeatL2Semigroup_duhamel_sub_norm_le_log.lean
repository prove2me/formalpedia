-- Prove2me | solution 1 for Chemotaxis.Paper1.weightedMovingHeatL2Semigroup_duhamel_sub_norm_le_log
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:30:34.669109+00:00
-- url     : https://prove2.me/submissions/7c95223f-5a89-49b8-a2e7-d4fa13b7db7c

import Mathlib
import Theorems.hex_75.hex_52.Thm_Chemotaxis_Paper1_weightedMovingHeatFullGenerator_local_integrable_bound
import Theorems.hex_52.hex_2e.Thm_Chemotaxis_Paper1_weightedMovingHeatSlopeErrorSchurData_toCLM_eq

set_option maxSynthPendingDepth 3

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
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Uniform operator bound for the totalized weighted heat semigroup when
both time variables lie in one compact interval. -/
theorem weightedMovingHeatL2Semigroup_norm_apply_le_compact_lag
    {eta c L R r q : ℝ} (hLR : L ≤ R)
    (hr : r ∈ Set.Icc L R) (hq : q ∈ Set.Icc L R)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Semigroup eta c (r - q) Z‖ ≤
      Real.exp (|eta ^ 2 - c * eta| * (R - L)) * ‖Z‖ := by
  by_cases hpos : 0 < r - q
  · calc
      ‖weightedMovingHeatL2Semigroup eta c (r - q) Z‖ ≤
          weightedMovingHeatGrowth eta c (r - q) * ‖Z‖ := by
        rw [weightedMovingHeatL2Semigroup_of_pos hpos]
        exact weightedMovingHeatL2Fun_norm_le hpos Z
      _ ≤ Real.exp (|eta ^ 2 - c * eta| * (R - L)) * ‖Z‖ := by
        gcongr
        unfold weightedMovingHeatGrowth
        apply Real.exp_le_exp.mpr
        calc
          (eta ^ 2 - c * eta) * (r - q) ≤
              |eta ^ 2 - c * eta| * (r - q) := by
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hpos.le
          _ ≤ |eta ^ 2 - c * eta| * (R - L) := by
            exact mul_le_mul_of_nonneg_left
              (by linarith [hr.2, hq.1]) (abs_nonneg _)
  · rcases (not_lt.mp hpos).eq_or_lt with hzero | hneg
    · have hz : r - q = 0 := hzero
      rw [hz, weightedMovingHeatL2Semigroup_zero,
        _root_.one_apply_eq_self]
      have hK : (1 : ℝ) ≤
          Real.exp (|eta ^ 2 - c * eta| * (R - L)) := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hLR)
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hK (norm_nonneg Z)
    · have hne : r - q ≠ 0 := ne_of_lt hneg
      simp only [weightedMovingHeatL2Semigroup,
        dif_neg (not_lt.mpr hneg.le), if_neg hne,
        _root_.zero_apply, norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg Z)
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
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact inverse-lag mass on the far part of a recent-window split. -/
theorem intervalIntegral_inv_sub_eq_log_div
    {a s h : ℝ} (hh : 0 < h) (ham : a ≤ s - h) :
    (∫ q in a..s - h, (s - q)⁻¹) = Real.log ((s - a) / h) := by
  rw [intervalIntegral.integral_comp_sub_left]
  have hsa : 0 < s - a := hh.trans_le (by linarith)
  rw [show s - (s - h) = h by ring, integral_inv_of_pos hh hsa]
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
/-- Integrating an inverse-lag majorant on the far history produces the
exact logarithmic factor. -/
theorem intervalIntegral_norm_le_const_mul_log_div
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s h C : ℝ} (hh : 0 < h) (ham : a ≤ s - h)
    {G : ℝ → E}
    (hGint : IntervalIntegrable G volume a (s - h))
    (hG : ∀ q ∈ Set.Icc a (s - h), ‖G q‖ ≤ C * (s - q)⁻¹) :
    ‖∫ q in a..s - h, G q‖ ≤ C * Real.log ((s - a) / h) := by
  have hinv : IntervalIntegrable (fun q : ℝ => (s - q)⁻¹)
      volume a (s - h) := by
    apply intervalIntegral.intervalIntegrable_inv
    · intro q hq
      rw [Set.uIcc_of_le ham] at hq
      have : 0 < s - q := hh.trans_le (by linarith [hq.2])
      exact ne_of_gt this
    · exact (continuous_const.sub continuous_id).continuousOn
  have hmajor : IntervalIntegrable (fun q : ℝ => C * (s - q)⁻¹)
      volume a (s - h) := hinv.const_mul C
  calc
    ‖∫ q in a..s - h, G q‖ ≤ ∫ q in a..s - h, ‖G q‖ :=
      intervalIntegral.norm_integral_le_integral_norm ham
    _ ≤ ∫ q in a..s - h, C * (s - q)⁻¹ :=
      intervalIntegral.integral_mono_on ham hGint.norm hmajor hG
    _ = C * ∫ q in a..s - h, (s - q)⁻¹ := by
      rw [intervalIntegral.integral_const_mul]
    _ = C * Real.log ((s - a) / h) := by
      rw [intervalIntegral_inv_sub_eq_log_div hh ham]
end Chemotaxis.Paper1
end
end

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {eta c a R s t K : ℝ}
    (haR : a < R) (_hK : 0 ≤ K)
    (has : a ≤ s) (hst : s ≤ t) (htR : t ≤ R)
    (hstep : 0 < t - s) (hfar : a ≤ s - (t - s))
    {F : ℝ → WholeLineRealL2}
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hTint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t)
    (hSint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (s - q) (F q))
      volume a s) :
    ‖(∫ q in a..t,
          weightedMovingHeatL2Semigroup eta c (t - q) (F q)) -
        ∫ q in a..s,
          weightedMovingHeatL2Semigroup eta c (s - q) (F q)‖ ≤
      3 * Real.exp (|eta ^ 2 - c * eta| * (R - a)) * K * (t - s) +
        weightedMovingHeatGeneratorHorizonConst eta c (R - a) * K *
          (t - s) * Real.log ((s - a) / (t - s)) := by
  let h : ℝ := t - s
  let m : ℝ := s - h
  let A : ℝ := Real.exp (|eta ^ 2 - c * eta| * (R - a))
  let Cg : ℝ := weightedMovingHeatGeneratorHorizonConst eta c (R - a)
  let Tfun : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Semigroup eta c (t - q) (F q)
  let Sfun : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Semigroup eta c (s - q) (F q)
  let Old : ℝ → WholeLineRealL2 := fun q => Tfun q - Sfun q
  have hat : a ≤ t := has.trans hst
  have haRle : a ≤ R := haR.le
  have hsR : s ≤ R := hst.trans htR
  have hpos : 0 < h := by simpa only [h] using hstep
  have ham : a ≤ m := by simpa only [m, h] using hfar
  have hms : m ≤ s := sub_le_self _ hpos.le
  have htmem : t ∈ Set.Icc a R := ⟨hat, htR⟩
  have hsmem : s ∈ Set.Icc a R := ⟨has, hsR⟩
  have hT_as : IntervalIntegrable Tfun volume a s := by
    apply hTint.mono_set
    rw [Set.uIcc_of_le hat, Set.uIcc_of_le has]
    exact Set.Icc_subset_Icc_right hst
  have hT_st : IntervalIntegrable Tfun volume s t := by
    apply hTint.mono_set
    rw [Set.uIcc_of_le hat, Set.uIcc_of_le hst]
    exact Set.Icc_subset_Icc_left has
  have hOld : IntervalIntegrable Old volume a s := hT_as.sub hSint
  have hOld_far : IntervalIntegrable Old volume a m := by
    apply hOld.mono_set
    rw [Set.uIcc_of_le has, Set.uIcc_of_le ham]
    exact Set.Icc_subset_Icc_right hms
  have hOld_near : IntervalIntegrable Old volume m s := by
    apply hOld.mono_set
    rw [Set.uIcc_of_le has, Set.uIcc_of_le hms]
    exact Set.Icc_subset_Icc_left ham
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
  have hnew_point : ∀ q ∈ Set.Icc s t, ‖Tfun q‖ ≤ A * K := by
    intro q hq
    have hqmem : q ∈ Set.Icc a R :=
      ⟨has.trans hq.1, hq.2.trans htR⟩
    calc
      ‖Tfun q‖ ≤ A * ‖F q‖ := by
        dsimp only [Tfun, A]
        exact weightedMovingHeatL2Semigroup_norm_apply_le_compact_lag
          haRle htmem hqmem (F q)
      _ ≤ A * K :=
        mul_le_mul_of_nonneg_left (hF q hqmem) (Real.exp_nonneg _)
  have hnew_bound : ‖∫ q in s..t, Tfun q‖ ≤ A * K * h := by
    simpa only [h] using
      intervalIntegral_norm_le_const_mul_sub hst hnew_point
  have hnear_point : ∀ q ∈ Set.Icc m s, ‖Old q‖ ≤ 2 * (A * K) := by
    intro q hq
    have hqmem : q ∈ Set.Icc a R :=
      ⟨ham.trans hq.1, hq.2.trans hsR⟩
    have htq : ‖Tfun q‖ ≤ A * K := by
      calc
        ‖Tfun q‖ ≤ A * ‖F q‖ := by
          dsimp only [Tfun, A]
          exact weightedMovingHeatL2Semigroup_norm_apply_le_compact_lag
            haRle htmem hqmem (F q)
        _ ≤ A * K :=
          mul_le_mul_of_nonneg_left (hF q hqmem) (Real.exp_nonneg _)
    have hsq : ‖Sfun q‖ ≤ A * K := by
      calc
        ‖Sfun q‖ ≤ A * ‖F q‖ := by
          dsimp only [Sfun, A]
          exact weightedMovingHeatL2Semigroup_norm_apply_le_compact_lag
            haRle hsmem hqmem (F q)
        _ ≤ A * K :=
          mul_le_mul_of_nonneg_left (hF q hqmem) (Real.exp_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith)
  have hnear_bound : ‖∫ q in m..s, Old q‖ ≤ 2 * (A * K) * h := by
    have hraw := intervalIntegral_norm_le_const_mul_sub hms hnear_point
    simpa only [m, h, sub_sub_cancel] using hraw
  have hfar_point : ∀ q ∈ Set.Icc a m,
      ‖Old q‖ ≤ Cg * K * h * (s - q)⁻¹ := by
    intro q hq
    have hr : 0 < s - q := by
      have : h ≤ s - q := by dsimp only [m] at hq; linarith [hq.2]
      exact hpos.trans_le this
    have hh0 : 0 ≤ h := hpos.le
    have hrH : (s - q) + h ≤ R - a := by
      dsimp only [h]
      linarith [hq.1, htR]
    have hsem :=
      weightedMovingHeatL2Semigroup_sub_norm_le_of_positive_lag
        (eta := eta) (c := c) hr hh0 hrH (F q)
    have hqmem : q ∈ Set.Icc a R :=
      ⟨hq.1, hq.2.trans (hms.trans hsR)⟩
    calc
      ‖Old q‖ =
          ‖weightedMovingHeatL2Semigroup eta c ((s - q) + h) (F q) -
            weightedMovingHeatL2Semigroup eta c (s - q) (F q)‖ := by
        dsimp only [Old, Tfun, Sfun, h]
        congr 3
        ring_nf
      _ ≤ (Cg * (s - q)⁻¹ * ‖F q‖) * h := by
        simpa only [Cg] using hsem
      _ ≤ (Cg * (s - q)⁻¹ * K) * h := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        apply mul_le_mul_of_nonneg_left (hF q hqmem)
        exact mul_nonneg
          (weightedMovingHeatGeneratorHorizonConst_nonneg
            (sub_nonneg.mpr haRle))
          (inv_nonneg.mpr hr.le)
      _ = Cg * K * h * (s - q)⁻¹ := by ring
  have hfar_bound : ‖∫ q in a..m, Old q‖ ≤
      Cg * K * h * Real.log ((s - a) / h) := by
    exact intervalIntegral_norm_le_const_mul_log_div hpos ham hOld_far hfar_point
  rw [show
      (∫ q in a..t,
          weightedMovingHeatL2Semigroup eta c (t - q) (F q)) -
        ∫ q in a..s,
          weightedMovingHeatL2Semigroup eta c (s - q) (F q) =
        (∫ q in a..t, Tfun q) - ∫ q in a..s, Sfun q by rfl,
    hdecomp]
  calc
    ‖((∫ q in a..m, Old q) + ∫ q in m..s, Old q) +
        ∫ q in s..t, Tfun q‖ ≤
      (‖∫ q in a..m, Old q‖ + ‖∫ q in m..s, Old q‖) +
          ‖∫ q in s..t, Tfun q‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (Cg * K * h * Real.log ((s - a) / h) +
          2 * (A * K) * h) + A * K * h :=
      add_le_add (add_le_add hfar_bound hnear_bound) hnew_bound
    _ = 3 * Real.exp (|eta ^ 2 - c * eta| * (R - a)) * K *
          (t - s) +
        weightedMovingHeatGeneratorHorizonConst eta c (R - a) * K *
          (t - s) * Real.log ((s - a) / (t - s)) := by
      dsimp only [A, Cg, h]
      ring
