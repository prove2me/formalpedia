-- Prove2me | Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
-- name    : CVQKD_VirtualSymmetry_GaussianLaw
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:39.870738+00:00
-- url     : https://prove2.me/theorems/deaccfdc-09a1-53c4-87ca-c0bb8752a561
-- title:
--   CVQKD definitions for VirtualSymmetry / GaussianLaw
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.GaussianLaw` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The normalized isotropic classical Gaussian law, in ordinary 2n-dimensional real/imaginary Lebesgue volume. The scale may approach zero without a uniform bound. Specifically, it provides `gaussianDensity`, `gaussianDensity_nonneg`, `gaussianDensity_outcomeAction`, `gaussianDensity_outcomeAction_symm`, `integrable_gaussianDensity`, `integral_gaussianDensity`, `measurable_gaussianDensity`, `measurable_gaussianDensity_comp` (8 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and passive symplectic/unitary invariance layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.GaussianLaw` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/GaussianLaw.lean#L12-L81

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The normalized isotropic classical Gaussian law, in ordinary 2n-dimensional
real/imaginary Lebesgue volume. The scale may approach zero without a uniform bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace CVQKD.VirtualSymmetry

/-- The manuscript density `(πs)^(-n) exp(-‖y‖²/s)`. -/
def gaussianDensity (n : ℕ) (s : ℝ) (y : Outcome n) : ℝ :=
  ((Real.pi * s) ^ n)⁻¹ * Real.exp (-‖y‖ ^ 2 / s)

theorem gaussianDensity_nonneg (n : ℕ) {s : ℝ} (hs : 0 < s) (y : Outcome n) :
    0 ≤ gaussianDensity n s y := by
  unfold gaussianDensity
  positivity

/-- Joint Borel measurability, even with an arbitrary measurable positive scale. -/
theorem measurable_gaussianDensity (n : ℕ) :
    Measurable (fun p : ℝ × Outcome n => gaussianDensity n p.1 p.2) := by
  unfold gaussianDensity
  fun_prop

theorem measurable_gaussianDensity_comp {L : Type*} [MeasurableSpace L]
    (n : ℕ) {s : L → ℝ} (hs : Measurable s) :
    Measurable (fun p : L × Outcome n => gaussianDensity n (s p.1) p.2) :=
  (measurable_gaussianDensity n).comp ((hs.comp measurable_fst).prodMk measurable_snd)

theorem integrable_gaussianDensity (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (gaussianDensity n s) volume := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Outcome n) (b := ((s⁻¹ : ℝ) : ℂ)) (by simpa using inv_pos.mpr hs)
    0 (0 : Outcome n)
  have hr := Complex.reCLM.integrable_comp hi
  have hreal : Integrable (fun y : Outcome n => Real.exp (-‖y‖ ^ 2 / s)) volume := by
    convert hr using 1
    ext y
    simp only [Complex.reCLM_apply, zero_mul, add_zero]
    have heq : -((s⁻¹ : ℝ) : ℂ) * (‖y‖ : ℂ) ^ 2 = ((-‖y‖ ^ 2 / s : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact hreal.const_mul _

theorem integral_gaussianDensity (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ y : Outcome n, gaussianDensity n s y ∂volume) = 1 := by
  have hd : Module.finrank ℝ (Outcome n) = 2 * n := by
    rw [finrank_real_of_complex]
    simp [Outcome]
  have hi := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := Outcome n) (b := s⁻¹) (inv_pos.mpr hs)
  have hexp : (∫ y : Outcome n, Real.exp (-‖y‖ ^ 2 / s) ∂volume) = (Real.pi * s) ^ n := by
    convert hi using 1
    · congr 1
      ext y
      congr 1
      ring
    · rw [hd]
      simp
  simp only [gaussianDensity, integral_const_mul]
  rw [hexp, inv_mul_cancel₀]
  exact pow_ne_zero _ (mul_ne_zero Real.pi_ne_zero (ne_of_gt hs))

@[simp] theorem gaussianDensity_outcomeAction (n : ℕ) (s : ℝ)
    (U : CVQKD.Invariant.ModeUnitary n) (y : Outcome n) :
    gaussianDensity n s (outcomeAction n U y) = gaussianDensity n s y := by
  unfold gaussianDensity
  rw [(outcomeAction n U).norm_map]

@[simp] theorem gaussianDensity_outcomeAction_symm (n : ℕ) (s : ℝ)
    (U : CVQKD.Invariant.ModeUnitary n) (y : Outcome n) :
    gaussianDensity n s ((outcomeAction n U).symm y) = gaussianDensity n s y := by
  unfold gaussianDensity
  rw [(outcomeAction n U).symm.norm_map]

end CVQKD.VirtualSymmetry


