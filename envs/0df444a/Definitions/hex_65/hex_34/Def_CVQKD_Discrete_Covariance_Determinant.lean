-- Prove2me | Definitions.hex_65.hex_34.Def_CVQKD_Discrete_Covariance_Determinant
-- name    : CVQKD_Discrete_Covariance_Determinant
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:35:58.336342+00:00
-- url     : https://prove2.me/theorems/65343722-4eef-50f0-842b-9ae8d5250c4d
-- title:
--   CVQKD definitions for Discrete / Covariance / Determinant
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Covariance.Determinant` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `added_precision`, `residualVariance`, `residualVariance_one`, `transverse_norm` (4 declarations in total).
--
--   Mathematically, these definitions belong to the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Covariance.Determinant` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Determinant.lean#L19-L59

import Definitions.hex_43.hex_f0.Def_CVQKD_Discrete_Covariance_Laplace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

/-- Variance of the linear combination of the two heterodyne outcomes
tested by the conditional thermal power. -/
def residualVariance (a b : ℝ) (w d : ℂ) : ℝ :=
  1 + (a/(1-a)*‖1-conj w*d‖^2 + 1/(1-b)*‖d-w‖^2) / (1-‖w‖^2)

theorem residualVariance_one {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb' : b < 1)
    {w : ℂ} (hw : ‖w‖ < 1) (d : ℂ) : 1 ≤ residualVariance a b w d := by
  have hh : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have h1 := sub_pos.mpr ha'
  have h2 := sub_pos.mpr hb'
  unfold residualVariance
  exact le_add_of_nonneg_right (by positivity)

theorem added_precision (A B t : ℝ) (Z d : ℂ) :
    (A+t)*(B+t*‖d‖^2) - ‖Z + ↑t*d‖^2 =
    (A*B-‖Z‖^2) + t*(B + A*‖d‖^2 - 2*(conj d*Z).re) := by
  rw [norm_add_sq_real, norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  simp only [RCLike.re_eq_complex_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im]
  ring

theorem transverse_norm (w d : ℂ) :
    ‖1-conj w*d‖^2 = 1 + ‖w‖^2 * ‖d‖^2 - 2*(conj d*w).re ∧
    ‖d-w‖^2 = ‖d‖^2 + ‖w‖^2 - 2*(conj d*w).re := by
  constructor <;> rw [norm_sub_sq_real,real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  all_goals simp only [norm_one,one_pow,norm_mul,mul_pow,RCLike.norm_conj,map_one,
    RCLike.re_eq_complex_re,mul_one,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  all_goals ring

end CVQKD.Discrete


