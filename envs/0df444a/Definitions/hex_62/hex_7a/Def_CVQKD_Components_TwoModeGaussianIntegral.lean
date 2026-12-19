-- Prove2me | Definitions.hex_62.hex_7a.Def_CVQKD_Components_TwoModeGaussianIntegral
-- name    : CVQKD_Components_TwoModeGaussianIntegral
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:30.187618+00:00
-- url     : https://prove2.me/theorems/627a4a34-6286-563e-af10-94f50ed39d13
-- title:
--   CVQKD definitions for Components / TwoModeGaussianIntegral
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.TwoModeGaussianIntegral` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. # Exact positive two-mode Gaussian integral This scalar result uses ordinary complex Lebesgue volume on both coordinates. Global integrability is proved from the integrable norm of the sections before Fubini is used. The two independent displacements need not be nonzero. Specifically, it provides `integrable_twoModeGaussian`, `integral_integral_twoModeGaussian`, `integral_twoModeGaussian`, `twoModeGaussian`, `integrable_integral_twoModeGaussian`, `integrable_twoModeGaussian_right`, `integral_twoModeGaussian_right`, `twoModeGaussian_complete_square`, `twoModeGaussian_split_right` (9 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.TwoModeGaussianIntegral` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/TwoModeGaussianIntegral.lean#L17-L106

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral

/-!
# Exact positive two-mode Gaussian integral

This scalar result uses ordinary complex Lebesgue volume on both coordinates.
Global integrability is proved from the integrable norm of the sections before
Fubini is used. The two independent displacements need not be nonzero.
-/

noncomputable section
open scoped ComplexConjugate
open MeasureTheory

namespace CVQKD.Components

/-- The positive scalar kernel for two coupled complex amplitudes. -/
def twoModeGaussian (a b h z w : ℂ) : ℝ :=
  Real.exp (-‖z‖ ^ 2 - ‖w‖ ^ 2 +
    2 * (a * conj z + b * conj w + h * conj z * conj w).re)

 theorem twoModeGaussian_split_right (a b h z w : ℂ) :
    twoModeGaussian a b h z w =
      Real.exp (-‖z‖ ^ 2 + 2 * (a * conj z).re) *
        Real.exp (-‖w‖ ^ 2 + 2 * (conj w * (b + h * conj z)).re) := by
  rw [twoModeGaussian, ← Real.exp_add]
  congr 1
  simp only [Complex.add_re, mul_add]
  simp only [Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

 theorem twoModeGaussian_complete_square (a b h z : ℂ) :
    -‖z‖ ^ 2 + 2 * (a * conj z).re + ‖b + h * conj z‖ ^ 2 =
      ‖b‖ ^ 2 + (-(1 - ‖h‖ ^ 2) * ‖z‖ ^ 2 +
        2 * (conj z * (a + h * conj b)).re) := by
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_conj]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

 theorem integrable_twoModeGaussian_right (a b h z : ℂ) :
    Integrable (twoModeGaussian a b h z) := by
  change Integrable (fun w : ℂ => twoModeGaussian a b h z w)
  have hi := (integrable_realGaussian (s := 1) (by norm_num) (b + h * conj z)).const_mul
    (Real.exp (-‖z‖ ^ 2 + 2 * (a * conj z).re))
  simpa only [neg_one_mul, twoModeGaussian_split_right] using hi

 theorem integral_twoModeGaussian_right (a b h z : ℂ) :
    (∫ w : ℂ, twoModeGaussian a b h z w) =
      (Real.pi * Real.exp (‖b‖ ^ 2)) *
        Real.exp (-(1 - ‖h‖ ^ 2) * ‖z‖ ^ 2 +
          2 * (conj z * (a + h * conj b)).re) := by
  simp_rw [twoModeGaussian_split_right]
  rw [integral_const_mul]
  have hi := integral_realGaussian (s := 1) (by norm_num) (b + h * conj z)
  simp only [neg_one_mul, div_one] at hi
  rw [hi]
  calc
    _ = Real.pi * Real.exp (-‖z‖ ^ 2 + 2 * (a * conj z).re +
        ‖b + h * conj z‖ ^ 2) := by simp only [Real.exp_add]; ring
    _ = _ := by
      rw [twoModeGaussian_complete_square, Real.exp_add]
      ring

 theorem integrable_integral_twoModeGaussian (a b : ℂ) {h : ℂ}
    (hh : ‖h‖ ^ 2 < 1) :
    Integrable (fun z : ℂ => ∫ w : ℂ, twoModeGaussian a b h z w) := by
  simp_rw [integral_twoModeGaussian_right]
  exact (integrable_realGaussian (sub_pos.mpr hh) (a + h * conj b)).const_mul
    (Real.pi * Real.exp (‖b‖ ^ 2))

/-- Absolute integrability over the full pair of complex coordinates. This is
established by the norm-section criterion, without presupposing Fubini. -/
theorem integrable_twoModeGaussian (a b : ℂ) {h : ℂ} (hh : ‖h‖ ^ 2 < 1) :
    Integrable (fun p : ℂ × ℂ => twoModeGaussian a b h p.1 p.2) := by
  rw [Measure.volume_eq_prod]
  have hc : Continuous (fun p : ℂ × ℂ => twoModeGaussian a b h p.1 p.2) := by
    unfold twoModeGaussian
    fun_prop
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (integrable_twoModeGaussian_right a b h), ?_⟩
  have hn (z w : ℂ) : ‖twoModeGaussian a b h z w‖ = twoModeGaussian a b h z w :=
    Real.norm_of_nonneg (Real.exp_nonneg _)
  simp_rw [hn]
  exact integrable_integral_twoModeGaussian a b hh

/-- The exact sequential integral, with the `w` coordinate integrated first. -/
theorem integral_integral_twoModeGaussian (a b : ℂ) {h : ℂ} (hh : ‖h‖ ^ 2 < 1) :
    (∫ z : ℂ, ∫ w : ℂ, twoModeGaussian a b h z w) =
      Real.pi ^ 2 / (1 - ‖h‖ ^ 2) *
        Real.exp (‖b‖ ^ 2 + ‖a + h * conj b‖ ^ 2 / (1 - ‖h‖ ^ 2)) := by
  simp_rw [integral_twoModeGaussian_right]
  rw [integral_const_mul, integral_realGaussian (sub_pos.mpr hh), Real.exp_add]
  ring

/-- The exact full-plane-pair integral with ordinary product Lebesgue volume. -/
theorem integral_twoModeGaussian (a b : ℂ) {h : ℂ} (hh : ‖h‖ ^ 2 < 1) :
    (∫ p : ℂ × ℂ, twoModeGaussian a b h p.1 p.2) =
      Real.pi ^ 2 / (1 - ‖h‖ ^ 2) *
        Real.exp (‖b‖ ^ 2 + ‖a + h * conj b‖ ^ 2 / (1 - ‖h‖ ^ 2)) := by
  rw [Measure.volume_eq_prod]
  rw [integral_prod _ (by
    simpa only [Measure.volume_eq_prod] using integrable_twoModeGaussian a b hh)]
  exact integral_integral_twoModeGaussian a b hh

end CVQKD.Components


