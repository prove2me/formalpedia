-- Prove2me | solution 1 for Chemotaxis.Paper1.weightedPopulation_inner_spatialGenerator_eq
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:06:53.777841+00:00
-- url     : https://prove2.me/submissions/cc5b412c-47ef-4749-8ad6-fa2b1eb63297

import Definitions.hex_ce.hex_76.Def_Chemotaxis_Paper1_Theorem12WeightedEnergy
import Definitions.hex_72.hex_88.Def_Chemotaxis_Paper1_WholeLineChemotaxisIBP
import Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Generic whole-line IBP with explicitly supplied first and second derivative
fields.  The derivative assumptions are only required on the topological support
needed by Mathlib's improper IBP theorem. -/
theorem wholeLine_diffusion_ibp_decay_with_derivatives
    (φ φx φxx : ℝ → ℝ)
    (hφ_deriv : ∀ x ∈ tsupport φx, HasDerivAt φ (φx x) x)
    (hφx_deriv : ∀ x ∈ tsupport φ, HasDerivAt φx (φxx x) x)
    (h_lhs_int : Integrable (fun x : ℝ => φ x * φxx x))
    (h_energy_int : Integrable (fun x : ℝ => φx x * φx x))
    (h_decay_bot : Tendsto (fun x : ℝ => φ x * φx x) atBot (𝓝 0))
    (h_decay_top : Tendsto (fun x : ℝ => φ x * φx x) atTop (𝓝 0)) :
    (∫ x : ℝ, φ x * φxx x) = -∫ x : ℝ, φx x * φx x := by
  have hIBP := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (A := ℝ) (u := φ) (v := φx) (u' := φx) (v' := φxx)
    (a' := (0 : ℝ)) (b' := (0 : ℝ))
    hφ_deriv hφx_deriv
    (by simpa [Pi.mul_def] using h_lhs_int)
    (by simpa [Pi.mul_def] using h_energy_int)
    (by simpa [Pi.mul_def] using h_decay_bot)
    (by simpa [Pi.mul_def] using h_decay_top)
  simpa [Pi.mul_def] using hIBP
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The formal weighted first population derivative is the actual spatial
derivative. -/
theorem weightedPopulation_space_hasDerivAt
    {η t x : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu : DifferentiableAt ℝ (u t) x) (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (weightedPopulation η u U t)
      (weightedPopulationX η u U t x) x := by
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (η * y))
      (η * Real.exp (η * x)) x := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      (((hasDerivAt_id x).const_mul η).exp)
  have hsub := hu.hasDerivAt.sub hU.hasDerivAt
  have hprod := hexp.mul hsub
  change HasDerivAt (fun y => Real.exp (η * y) * (u t y - U y))
    (η * (Real.exp (η * x) * (u t x - U x)) +
      Real.exp (η * x) * (deriv (u t) x - deriv U x)) x
  refine hprod.congr_deriv ?_
  simp only [Pi.sub_apply]
  ring
/-- The formal weighted second population derivative is the derivative of the
formal first derivative under explicit `C²` regularity. -/
theorem weightedPopulationX_space_hasDerivAt
    {η t x : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U) :
    HasDerivAt (weightedPopulationX η u U t)
      (weightedPopulationXX η u U t x) x := by
  have hu1 : ContDiff ℝ 1 (u t) := hu2.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 U := hU2.of_le (by norm_num)
  have hW := weightedPopulation_space_hasDerivAt
    (η := η) (t := t) (x := x)
    ((contDiff_one_iff_deriv.mp hu1).1 x)
    ((contDiff_one_iff_deriv.mp hU1).1 x)
  have hu2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (u t) := by
    have hsimpa := hu2
    exact hsimpa
  have hU2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) U := by
    have hsimpa := hU2
    exact hsimpa
  have hud1 : ContDiff ℝ 1 (deriv (u t)) :=
    (contDiff_succ_iff_deriv.mp hu2').2.2
  have hUd1 : ContDiff ℝ 1 (deriv U) :=
    (contDiff_succ_iff_deriv.mp hU2').2.2
  have hdsub :=
    ((contDiff_one_iff_deriv.mp hud1).1 x).hasDerivAt.sub
      ((contDiff_one_iff_deriv.mp hUd1).1 x).hasDerivAt
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (η * y))
      (η * Real.exp (η * x)) x := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      (((hasDerivAt_id x).const_mul η).exp)
  have hsum := hW.const_mul η |>.add (hexp.mul hdsub)
  have huiter : iteratedDeriv 2 (u t) x = deriv (deriv (u t)) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hUiter : iteratedDeriv 2 U x = deriv (deriv U) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  convert hsum using 1 <;> (try rfl)
  · simp [weightedPopulationXX, weightedPopulationX,
      weightedPopulation, huiter, hUiter]
    ring
/-- Whole-line diffusion IBP for the actual weighted population perturbation,
with its formal first and second derivative fields now realized. -/
theorem weightedPopulation_diffusion_ibp
    {η t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hlhs : Integrable (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationXX η u U t x))
    (hgrad : Integrable (fun x =>
      weightedPopulationX η u U t x *
        weightedPopulationX η u U t x))
    (hdecay_bot : Tendsto (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationX η u U t x) atBot (𝓝 0))
    (hdecay_top : Tendsto (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationX η u U t x) atTop (𝓝 0)) :
    (∫ x, weightedPopulation η u U t x *
        weightedPopulationXX η u U t x) =
      -∫ x, (weightedPopulationX η u U t x) ^ 2 := by
  have hu1 : ContDiff ℝ 1 (u t) := hu2.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 U := hU2.of_le (by norm_num)
  have hfirst : ∀ x,
      HasDerivAt (weightedPopulation η u U t)
        (weightedPopulationX η u U t x) x := by
    intro x
    exact weightedPopulation_space_hasDerivAt
      ((contDiff_one_iff_deriv.mp hu1).1 x)
      ((contDiff_one_iff_deriv.mp hU1).1 x)
  have hsecond : ∀ x,
      HasDerivAt (weightedPopulationX η u U t)
        (weightedPopulationXX η u U t x) x := by
    intro x
    exact weightedPopulationX_space_hasDerivAt hu2 hU2
  have hIBP :=
    _root_.Chemotaxis.Paper1.wholeLine_diffusion_ibp_decay_with_derivatives
      (weightedPopulation η u U t)
      (weightedPopulationX η u U t)
      (weightedPopulationXX η u U t)
      (fun x _ => hfirst x) (fun x _ => hsecond x)
      hlhs hgrad hdecay_bot hdecay_top
  simpa [pow_two] using hIBP
/-- The constant moving-frame drift contributes zero on the whole line.  The
boundary condition is stated as decay of `W²`, which is exactly the boundary
term in integration by parts. -/
theorem wholeLine_weightedDriftIntegral_eq_zero
    (W Wx : ℝ → ℝ)
    (hW_deriv : ∀ x ∈ tsupport W, HasDerivAt W (Wx x) x)
    (hcross_int : Integrable (fun x : ℝ => Wx x * W x))
    (hdecay_bot : Tendsto (fun x : ℝ => W x * W x) atBot (𝓝 0))
    (hdecay_top : Tendsto (fun x : ℝ => W x * W x) atTop (𝓝 0)) :
    (∫ x : ℝ, Wx x * W x) = 0 := by
  have hcross_int' : Integrable (fun x : ℝ => W x * Wx x) := by
    simpa [mul_comm] using hcross_int
  have hIBP := Chemotaxis.Paper1.wholeLine_chemotaxis_postIBP_with_derivatives
    W Wx W Wx hW_deriv hW_deriv hcross_int' hcross_int
      hdecay_bot hdecay_top
  have hsame : (∫ x : ℝ, W x * Wx x) = ∫ x : ℝ, Wx x * W x := by
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [hsame] at hIBP
  linarith
/-- Drift cancellation for the realized weighted population derivative. -/
theorem weightedPopulation_driftIntegral_eq_zero
    {η t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu1 : ContDiff ℝ 1 (u t)) (hU1 : ContDiff ℝ 1 U)
    (hcross : Integrable (fun x =>
      weightedPopulationX η u U t x *
        weightedPopulation η u U t x))
    (hdecay_bot : Tendsto (fun x =>
      weightedPopulation η u U t x *
        weightedPopulation η u U t x) atBot (𝓝 0))
    (hdecay_top : Tendsto (fun x =>
      weightedPopulation η u U t x *
        weightedPopulation η u U t x) atTop (𝓝 0)) :
    (∫ x, weightedPopulationX η u U t x *
        weightedPopulation η u U t x) = 0 := by
  apply wholeLine_weightedDriftIntegral_eq_zero
    (weightedPopulation η u U t)
    (weightedPopulationX η u U t)
  · intro x _
    exact weightedPopulation_space_hasDerivAt
      ((contDiff_one_iff_deriv.mp hu1).1 x)
      ((contDiff_one_iff_deriv.mp hU1).1 x)
  · exact hcross
  · exact hdecay_bot
  · exact hdecay_top
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Three-term square estimate used to recover the classical Hessian from
the full constant-coefficient generator. -/
theorem sub_sub_sq_le_three_sum_sq (a b c : ℝ) :
    (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - (-b)), sq_nonneg (a - (-c)),
    sq_nonneg ((-b) - (-c))]
/-- If the full moving/conjugated generator is in `L2`, and the value and
first derivative are in `L2`, then the genuine classical second derivative
is in `L2`.  The decomposition is explicit so this result is independent of
how the generator bound was obtained. -/
theorem secondDerivative_sq_integrable_of_generator_decomposition
    {d lambda : ℝ} {G W Wx Wxx : ℝ → ℝ}
    (hWxx_meas : AEStronglyMeasurable Wxx volume)
    (hdecomp : ∀ x, G x = Wxx x + d * Wx x + lambda * W x)
    (hG2 : Integrable (fun x : ℝ => G x ^ 2) volume)
    (hW2 : Integrable (fun x : ℝ => W x ^ 2) volume)
    (hWx2 : Integrable (fun x : ℝ => Wx x ^ 2) volume) :
    Integrable (fun x : ℝ => Wxx x ^ 2) volume := by
  let major : ℝ → ℝ := fun x =>
    3 * (G x ^ 2 + (d * Wx x) ^ 2 + (lambda * W x) ^ 2)
  have hdWx : Integrable (fun x : ℝ => (d * Wx x) ^ 2) volume := by
    simpa only [mul_pow] using hWx2.const_mul (d ^ 2)
  have hlW : Integrable (fun x : ℝ => (lambda * W x) ^ 2) volume := by
    simpa only [mul_pow] using hW2.const_mul (lambda ^ 2)
  have hmajor : Integrable major volume := by
    exact ((hG2.add hdWx).add hlW).const_mul 3
  refine hmajor.mono' (hWxx_meas.pow 2) ?_
  filter_upwards with x
  have hpoint := sub_sub_sq_le_three_sum_sq
    (G x) (d * Wx x) (lambda * W x)
  have hWxx : Wxx x = G x - d * Wx x - lambda * W x := by
    rw [hdecomp x]
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hWxx]
  simpa only [major] using hpoint
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Two square-integrable continuous real fields have an integrable product.
This is the whole-line Young inequality in the exact form needed for the
energy boundary terms. -/
theorem integrable_mul_of_sq_integrable_of_continuous
    {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun x => (f x) ^ 2))
    (hg2 : Integrable (fun x => (g x) ^ 2)) :
    Integrable (fun x => f x * g x) := by
  let dom : ℝ → ℝ := fun x =>
    (1 / 2 : ℝ) * (f x) ^ 2 + (1 / 2 : ℝ) * (g x) ^ 2
  have hdom : Integrable dom := by
    dsimp [dom]
    exact (hf2.const_mul (1 / 2 : ℝ)).add
      (hg2.const_mul (1 / 2 : ℝ))
  refine Integrable.mono' hdom (hf.mul hg).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  have hyoung := two_mul_le_add_sq |f x| |g x|
  rw [sq_abs, sq_abs] at hyoung
  dsimp [dom]
  rw [abs_mul]
  nlinarith
/-- The whole-line boundary decay used by diffusion integration by parts and
drift cancellation follows from the weighted `H²` integrability already
needed by the energy identity.  Thus these four tail limits and the drift
product integrability are not independent Cauchy hypotheses. -/
theorem weightedPopulation_spatial_product_data
    {η t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hW2 : Integrable (fun x =>
      (weightedPopulation η u U t x) ^ 2))
    (hWx2 : Integrable (fun x =>
      (weightedPopulationX η u U t x) ^ 2))
    (hWWxx : Integrable (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationXX η u U t x)) :
    Integrable (fun x =>
        weightedPopulationX η u U t x *
          weightedPopulation η u U t x) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) atBot (𝓝 0) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) atTop (𝓝 0) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulation η u U t x) atBot (𝓝 0) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulation η u U t x) atTop (𝓝 0) := by
  have hu1 : ContDiff ℝ 1 (u t) := hu2.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 U := hU2.of_le (by norm_num)
  have hWder : ∀ x,
      HasDerivAt (weightedPopulation η u U t)
        (weightedPopulationX η u U t x) x := by
    intro x
    exact weightedPopulation_space_hasDerivAt
      ((contDiff_one_iff_deriv.mp hu1).1 x)
      ((contDiff_one_iff_deriv.mp hU1).1 x)
  have hWxder : ∀ x,
      HasDerivAt (weightedPopulationX η u U t)
        (weightedPopulationXX η u U t x) x := by
    intro x
    exact weightedPopulationX_space_hasDerivAt hu2 hU2
  have hWcont : Continuous (weightedPopulation η u U t) :=
    continuous_iff_continuousAt.mpr fun x => (hWder x).continuousAt
  have hWxcont : Continuous (weightedPopulationX η u U t) :=
    continuous_iff_continuousAt.mpr fun x => (hWxder x).continuousAt
  have hWWx : Integrable (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationX η u U t x) :=
    integrable_mul_of_sq_integrable_of_continuous
      hWcont hWxcont hW2 hWx2
  have hWxW : Integrable (fun x =>
      weightedPopulationX η u U t x *
        weightedPopulation η u U t x) := by
    simpa only [mul_comm] using hWWx
  have hWxWx : Integrable (fun x =>
      weightedPopulationX η u U t x *
        weightedPopulationX η u U t x) := by
    simpa only [pow_two] using hWx2
  have hdiffDerivInt : Integrable (fun x =>
      weightedPopulationX η u U t x *
          weightedPopulationX η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationXX η u U t x) :=
    hWxWx.add hWWxx
  have hdiffDeriv : ∀ x, HasDerivAt
      (fun y => weightedPopulation η u U t y *
        weightedPopulationX η u U t y)
      (weightedPopulationX η u U t x *
          weightedPopulationX η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationXX η u U t x) x := by
    intro x
    exact (hWder x).mul (hWxder x)
  have hdiffBot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (a := 0) (fun x _hx => hdiffDeriv x)
    hdiffDerivInt.integrableOn hWWx.integrableOn
  have hdiffTop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun x _hx => hdiffDeriv x)
    hdiffDerivInt.integrableOn hWWx.integrableOn
  have hdriftInt : Integrable (fun x =>
      weightedPopulation η u U t x *
        weightedPopulation η u U t x) := by
    simpa only [pow_two] using hW2
  have hdriftDerivInt : Integrable (fun x =>
      weightedPopulationX η u U t x *
          weightedPopulation η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) :=
    hWxW.add hWWx
  have hdriftDeriv : ∀ x, HasDerivAt
      (fun y => weightedPopulation η u U t y *
        weightedPopulation η u U t y)
      (weightedPopulationX η u U t x *
          weightedPopulation η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) x := by
    intro x
    exact (hWder x).mul (hWder x)
  have hdriftBot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (a := 0) (fun x _hx => hdriftDeriv x)
    hdriftDerivInt.integrableOn hdriftInt.integrableOn
  have hdriftTop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun x _hx => hdriftDeriv x)
    hdriftDerivInt.integrableOn hdriftInt.integrableOn
  exact ⟨hWxW, hdiffBot, hdiffTop, hdriftBot, hdriftTop⟩
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The formal weighted second derivative is continuous under the same `C²`
slice hypotheses already consumed by the diffusion identity. -/
theorem weightedPopulationXX_continuous
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U) :
    Continuous (weightedPopulationXX eta u U t) := by
  have hWcont : Continuous (weightedPopulation eta u U t) := by
    unfold weightedPopulation
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        (hu2.continuous.sub hU2.continuous)
  have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hud : Continuous (deriv (u t)) :=
    hu2.continuous_deriv (by norm_num)
  have hUd : Continuous (deriv U) :=
    hU2.continuous_deriv (by norm_num)
  have hu2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (u t) := by
    exact hu2
  have hU2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) U := by
    exact hU2
  have hudd : Continuous (deriv (deriv (u t))) :=
    ((contDiff_succ_iff_deriv.mp hu2').2.2).continuous_deriv (by norm_num)
  have hUdd : Continuous (deriv (deriv U)) :=
    ((contDiff_succ_iff_deriv.mp hU2').2.2).continuous_deriv (by norm_num)
  have hiteru : Continuous (fun x => iteratedDeriv 2 (u t) x) := by
    have hsimpa := hudd; simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ] at hsimpa ⊢;
    exact hsimpa
  have hiterU : Continuous (fun x => iteratedDeriv 2 U x) := by
    have hsimpa := hUdd; simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ] at hsimpa ⊢;
    exact hsimpa
  unfold weightedPopulationXX
  exact ((continuous_const.mul hWcont).add
      (((continuous_const.mul hexp).mul (hud.sub hUd)))).add
    (hexp.mul (hiteru.sub hiterU))
/-- The weighted closeness integral is exactly the square integral of the
formal weighted population perturbation. -/
theorem weightedPopulation_sq_integrable_of_weighted_difference
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2)) :
    Integrable (fun x =>
      (weightedPopulation eta u U t x) ^ 2) := by
  refine hclose.congr (Eventually.of_forall fun x => ?_)
  change Real.exp (2 * eta * x) * |u t x - U x| ^ 2 =
    (Real.exp (eta * x) * (u t x - U x)) ^ 2
  rw [mul_pow, sq_abs]
  congr 1
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring
/-- **Reduction of `hdiff_int`.**  Weighted closeness supplies the `W²`
factor, while an independently established weighted `Wₓₓ²` estimate supplies
the second factor.  Continuous `C²` representatives then make `W * Wₓₓ`
integrable by the whole-line Young inequality.

The genuinely analytic remaining premise is `hWxx2`; this theorem does not
claim to produce it from unweighted pointwise regularity. -/
theorem weightedPopulation_mul_XX_integrable_of_XX_sq
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2))
    (hWxx2 : Integrable (fun x =>
      (weightedPopulationXX eta u U t x) ^ 2)) :
    Integrable (fun x =>
      weightedPopulation eta u U t x *
        weightedPopulationXX eta u U t x) := by
  have hW2 := weightedPopulation_sq_integrable_of_weighted_difference
    hclose
  have hWcont : Continuous (weightedPopulation eta u U t) := by
    unfold weightedPopulation
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        (hu2.continuous.sub hU2.continuous)
  exact integrable_mul_of_sq_integrable_of_continuous
    hWcont (weightedPopulationXX_continuous hu2 hU2) hW2 hWxx2
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The final algebraic H² step for a weighted perturbation slice.  Once the
full conjugated generator has been put in L² by the preceding Duhamel
estimate, this turns the classical generator decomposition into the genuine
weighted second-derivative integrability consumed by the Henry energy. -/
theorem weightedPopulationXX_sq_integrable_of_generator
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {G : ℝ → ℝ}
    (hWxx_meas : AEStronglyMeasurable
      (weightedPopulationXX eta (coMovingPath c u) U t) volume)
    (hdecomp : ∀ x, G x =
      weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x)
    (hG2 : Integrable (fun x => G x ^ 2) volume)
    (hW2 : Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x ^ 2) volume)
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2) volume) :
    Integrable (fun x =>
      weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) volume := by
  exact secondDerivative_sq_integrable_of_generator_decomposition
    (Wxx := weightedPopulationXX eta (coMovingPath c u) U t)
    (W := weightedPopulation eta (coMovingPath c u) U t)
    (Wx := weightedPopulationX eta (coMovingPath c u) U t)
    hWxx_meas hdecomp hG2 hW2 hWx2
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A square-integrable concrete conjugated generator, together with the
already-established value and first-derivative estimates, gives both the
weighted second derivative and the diffusion density `W * Wxx` in `L2` and
`L1`, respectively. -/
theorem weightedPopulationXX_and_diffusion_integrable_of_spatialGenerator_sq
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hgenerator2 : Integrable (fun x =>
      (weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x) ^ 2)) :
    Integrable (fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) ∧
      Integrable (fun x =>
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) := by
  have hWxxMeas : AEStronglyMeasurable
      (weightedPopulationXX eta (coMovingPath c u) U t) volume :=
    (weightedPopulationXX_continuous hu2 hU2).aestronglyMeasurable
  have hW2 : Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x ^ 2) :=
    weightedPopulation_sq_integrable_of_weighted_difference hclose
  have hWxx2 : Integrable (fun x =>
      weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) := by
    exact weightedPopulationXX_sq_integrable_of_generator
      (G := fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x +
          (c - 2 * eta) *
            weightedPopulationX eta (coMovingPath c u) U t x +
          (eta ^ 2 - c * eta) *
            weightedPopulation eta (coMovingPath c u) U t x)
      hWxxMeas (fun _ => rfl) hgenerator2 hW2 hWx2
  exact ⟨hWxx2,
    weightedPopulation_mul_XX_integrable_of_XX_sq
      hu2 hU2 hclose hWxx2⟩
/-- The companion product `Wx * Wxx` is integrable once both factors are
square integrable.  It is useful for later differentiated estimates, though
the diffusion term in the current Henry energy consumes `W * Wxx`. -/
theorem weightedPopulationX_mul_XX_integrable_of_XX_sq
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hWxx2 : Integrable (fun x =>
      weightedPopulationXX eta (coMovingPath c u) U t x ^ 2)) :
    Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x *
        weightedPopulationXX eta (coMovingPath c u) U t x) := by
  have hWxCont : Continuous
      (weightedPopulationX eta (coMovingPath c u) U t) :=
    continuous_iff_continuousAt.mpr fun x =>
      (weightedPopulationX_space_hasDerivAt
        (η := eta) (t := t) (x := x)
        (u := coMovingPath c u) (U := U) hu2 hU2).continuousAt
  have hWxxCont : Continuous
      (weightedPopulationXX eta (coMovingPath c u) U t) :=
    weightedPopulationXX_continuous hu2 hU2
  exact integrable_mul_of_sq_integrable_of_continuous
    hWxCont hWxxCont hWx2 hWxx2
/-- Complete diffusion data from a concrete conjugated-generator `L2`
estimate.  Besides the two product integrability statements, this records
the exact whole-line integration-by-parts identity consumed in the energy
calculation. -/
theorem weightedPopulation_diffusion_data_of_spatialGenerator_sq
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hgenerator2 : Integrable (fun x =>
      (weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x) ^ 2)) :
    Integrable (fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) ∧
      Integrable (fun x =>
        weightedPopulationX eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) ∧
      Integrable (fun x =>
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) ∧
      (∫ x, weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) =
        -∫ x, weightedPopulationX eta (coMovingPath c u) U t x ^ 2 := by
  obtain ⟨hWxx2, hWWxx⟩ :=
    weightedPopulationXX_and_diffusion_integrable_of_spatialGenerator_sq
      hu2 hU2 hclose hWx2 hgenerator2
  have hWxWxx := weightedPopulationX_mul_XX_integrable_of_XX_sq
    hu2 hU2 hWx2 hWxx2
  have hW2 : Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x ^ 2) :=
    weightedPopulation_sq_integrable_of_weighted_difference hclose
  obtain ⟨_hWxW, hdecayBot, hdecayTop, _hW2Bot, _hW2Top⟩ :=
    weightedPopulation_spatial_product_data
      hu2 hU2 hW2 hWx2 hWWxx
  have hgrad : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x *
        weightedPopulationX eta (coMovingPath c u) U t x) := by
    simpa only [pow_two] using hWx2
  have hibp := weightedPopulation_diffusion_ibp
    hu2 hU2 hWWxx hgrad hdecayBot hdecayTop
  exact ⟨hWxx2, hWxWxx, hWWxx, hibp⟩
end Chemotaxis.Paper1
end
end

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {Z X A : WholeLineRealL2}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hZrep : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      weightedPopulation eta (coMovingPath c u) U t)
    (hXrep : ((X : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      weightedPopulationX eta (coMovingPath c u) U t)
    (hArep : ((A : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x +
          (c - 2 * eta) *
            weightedPopulationX eta (coMovingPath c u) U t x +
          (eta ^ 2 - c * eta) *
            weightedPopulation eta (coMovingPath c u) U t x) :
    ⟪Z, A⟫ = -‖X‖ ^ 2 + (eta ^ 2 - c * eta) * ‖Z‖ ^ 2 := by
  let W : ℝ → ℝ :=
    weightedPopulation eta (coMovingPath c u) U t
  let Wx : ℝ → ℝ :=
    weightedPopulationX eta (coMovingPath c u) U t
  let Wxx : ℝ → ℝ :=
    weightedPopulationXX eta (coMovingPath c u) U t
  let G : ℝ → ℝ := fun x =>
    Wxx x + (c - 2 * eta) * Wx x + (eta ^ 2 - c * eta) * W x
  have hA2 : Integrable (fun x : ℝ => ((A : WholeLineRealL2) x) ^ 2)
      volume :=
    (memLp_two_iff_integrable_sq (Lp.memLp A).1).1 (Lp.memLp A)
  have hG2 : Integrable (fun x : ℝ => G x ^ 2) volume := by
    apply hA2.congr
    filter_upwards [hArep] with x hx
    simp only [G, W, Wx, Wxx, hx]
  obtain ⟨hWxx2, _hWxWxx, hWWxx, hibp⟩ :=
    weightedPopulation_diffusion_data_of_spatialGenerator_sq
      hu2 hU2 hclose hWx2 hG2
  have hWWxx' : Integrable (fun x : ℝ => W x * Wxx x) volume := by
    simpa only [W, Wxx] using hWWxx
  have hW2 : Integrable (fun x : ℝ => W x ^ 2) volume := by
    simpa only [W] using
      weightedPopulation_sq_integrable_of_weighted_difference hclose
  obtain ⟨hWxW, _hdiffBot, _hdiffTop, hdriftBot, hdriftTop⟩ :=
    weightedPopulation_spatial_product_data
      hu2 hU2 hW2 hWx2 hWWxx
  have hdrift : (∫ x : ℝ, Wx x * W x) = 0 := by
    exact weightedPopulation_driftIntegral_eq_zero
      (hu2.of_le (by norm_num)) (hU2.of_le (by norm_num))
      hWxW hdriftBot hdriftTop
  have hW_Wx : Integrable (fun x : ℝ => W x * Wx x) volume := by
    simpa only [mul_comm] using hWxW
  have hW_W : Integrable (fun x : ℝ => W x * W x) volume := by
    simpa only [pow_two] using hW2
  have hW_dWx : Integrable
      (fun x : ℝ => W x * ((c - 2 * eta) * Wx x)) volume := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      hW_Wx.const_mul (c - 2 * eta)
  have hW_kW : Integrable
      (fun x : ℝ => W x * ((eta ^ 2 - c * eta) * W x)) volume := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      hW_W.const_mul (eta ^ 2 - c * eta)
  have hdInt :
      (∫ x : ℝ, W x * ((c - 2 * eta) * Wx x)) =
        (c - 2 * eta) * (∫ x : ℝ, W x * Wx x) := by
    rw [show (fun x : ℝ => W x * ((c - 2 * eta) * Wx x)) =
        fun x => (c - 2 * eta) * (W x * Wx x) by
      funext x
      ring,
      integral_const_mul]
  have hkInt :
      (∫ x : ℝ, W x * ((eta ^ 2 - c * eta) * W x)) =
        (eta ^ 2 - c * eta) * (∫ x : ℝ, W x * W x) := by
    rw [show (fun x : ℝ => W x * ((eta ^ 2 - c * eta) * W x)) =
        fun x => (eta ^ 2 - c * eta) * (W x * W x) by
      funext x
      ring,
      integral_const_mul]
  have hexpand :
      (∫ x : ℝ, W x * G x) =
        (∫ x : ℝ, W x * Wxx x) +
          (c - 2 * eta) * (∫ x : ℝ, W x * Wx x) +
          (eta ^ 2 - c * eta) * (∫ x : ℝ, W x * W x) := by
    have hs1 :
        (∫ x : ℝ, (W x * Wxx x +
            W x * ((c - 2 * eta) * Wx x)) +
          W x * ((eta ^ 2 - c * eta) * W x)) =
        (∫ x : ℝ, W x * Wxx x +
          W x * ((c - 2 * eta) * Wx x)) +
        ∫ x : ℝ, W x * ((eta ^ 2 - c * eta) * W x) := by
      exact integral_add (hWWxx'.add hW_dWx) hW_kW
    have hs2 :
        (∫ x : ℝ, W x * Wxx x +
          W x * ((c - 2 * eta) * Wx x)) =
        (∫ x : ℝ, W x * Wxx x) +
          ∫ x : ℝ, W x * ((c - 2 * eta) * Wx x) := by
      exact integral_add hWWxx' hW_dWx
    calc
      (∫ x : ℝ, W x * G x) =
          ∫ x : ℝ, (W x * Wxx x +
              W x * ((c - 2 * eta) * Wx x)) +
            W x * ((eta ^ 2 - c * eta) * W x) := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [G]
        ring
      _ = (∫ x : ℝ, W x * Wxx x +
            W x * ((c - 2 * eta) * Wx x)) +
          ∫ x : ℝ, W x * ((eta ^ 2 - c * eta) * W x) := hs1
      _ = ((∫ x : ℝ, W x * Wxx x) +
            ∫ x : ℝ, W x * ((c - 2 * eta) * Wx x)) +
          ∫ x : ℝ, W x * ((eta ^ 2 - c * eta) * W x) := by rw [hs2]
      _ = (∫ x : ℝ, W x * Wxx x) +
          (c - 2 * eta) * (∫ x : ℝ, W x * Wx x) +
          (eta ^ 2 - c * eta) * (∫ x : ℝ, W x * W x) := by
        rw [hdInt, hkInt]
  have hinnerA : (∫ x : ℝ, W x * G x) = ⟪Z, A⟫ := by
    exact wholeLineIntegral_mul_eq_inner_of_aeEq Z A
      (by simpa only [W] using hZrep) (by simpa only [G, W, Wx, Wxx] using hArep)
  have hinnerX : (∫ x : ℝ, Wx x * Wx x) = ‖X‖ ^ 2 := by
    have h := wholeLineIntegral_mul_eq_inner_of_aeEq X X
      (by simpa only [Wx] using hXrep) (by simpa only [Wx] using hXrep)
    rwa [real_inner_self_eq_norm_sq] at h
  have hinnerZ : (∫ x : ℝ, W x * W x) = ‖Z‖ ^ 2 := by
    have h := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z
      (by simpa only [W] using hZrep) (by simpa only [W] using hZrep)
    rwa [real_inner_self_eq_norm_sq] at h
  have hdrift' : (∫ x : ℝ, W x * Wx x) = 0 := by
    simpa only [mul_comm] using hdrift
  have hibp' : (∫ x : ℝ, W x * Wxx x) =
      -∫ x : ℝ, Wx x * Wx x := by
    simpa only [W, Wx, Wxx, pow_two] using hibp
  calc
    ⟪Z, A⟫ = ∫ x : ℝ, W x * G x := hinnerA.symm
    _ = (∫ x : ℝ, W x * Wxx x) +
          (c - 2 * eta) * (∫ x : ℝ, W x * Wx x) +
          (eta ^ 2 - c * eta) * (∫ x : ℝ, W x * W x) := hexpand
    _ = -(∫ x : ℝ, Wx x * Wx x) +
          (eta ^ 2 - c * eta) * (∫ x : ℝ, W x * W x) := by
      rw [hibp', hdrift']
      ring
    _ = -‖X‖ ^ 2 + (eta ^ 2 - c * eta) * ‖Z‖ ^ 2 := by
      rw [hinnerX, hinnerZ]
