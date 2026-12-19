-- Prove2me | Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
-- name    : CVQKD_Components_ComplexGaussianIntegral
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:05.112582+00:00
-- url     : https://prove2.me/theorems/9f889a96-ea92-558d-b221-e47d12cac758
-- title:
--   CVQKD definitions for Components / ComplexGaussianIntegral
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ComplexGaussianIntegral` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. # Scalar complex Gaussian integrals for ordinary optical volume The integration measure is ordinary Lebesgue `volume` on `ℂ`. The two independent linear coefficients may be arbitrary complex numbers. In particular, the off-diagonal formula imposes no conjugacy, nonvanishing, or covariance premise. Specifically, it provides `integrable_complexGaussian`, `integrable_realGaussian`, `integral_complexGaussian`, `integral_realGaussian`, `complexGaussian_exponent_reIm`, `complexGaussian_real_specialization` (6 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ComplexGaussianIntegral` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/ComplexGaussianIntegral.lean#L18-L107

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Scalar complex Gaussian integrals for ordinary optical volume

The integration measure is ordinary Lebesgue `volume` on `ℂ`. The two
independent linear coefficients may be arbitrary complex numbers. In particular,
the off-diagonal formula imposes no conjugacy, nonvanishing, or covariance premise.
-/

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace CVQKD.Components

 theorem complexGaussian_exponent_reIm (s : ℝ) (u v z : ℂ) :
    -(s : ℂ) * (‖z‖ : ℂ) ^ 2 + u * z + v * conj z =
      -(s : ℂ) * ((z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2) +
        (u + v) * (z.re : ℂ) + ((u - v) * Complex.I) * (z.im : ℂ) := by
  have hn : (‖z‖ : ℂ) ^ 2 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
    push_cast
    ring
  rw [hn]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Absolute Bochner integrability of the scalar complex Gaussian, including
arbitrary independent off-diagonal linear coefficients. -/
theorem integrable_complexGaussian {s : ℝ} (hs : 0 < s) (u v : ℂ) :
    Integrable (fun z : ℂ =>
      Complex.exp (-(s : ℂ) * (‖z‖ : ℂ) ^ 2 + u * z + v * conj z)) := by
  have hf := GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := Fin 2) (b := (s : ℂ))
    (by simpa using hs) ![u + v, (u - v) * Complex.I]
  have hc := (Complex.volume_preserving_equiv_pi.integrable_comp_emb
    Complex.measurableEquivPi.measurableEmbedding).mpr hf
  apply hc.congr
  filter_upwards with z
  apply congrArg Complex.exp
  simpa only [Function.comp_apply, Complex.measurableEquivPi_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc]
    using (complexGaussian_exponent_reIm s u v z).symm

/-- The exact scalar off-diagonal Gaussian integral with ordinary complex
Lebesgue measure; no normalization of the measure is implicit. -/
theorem integral_complexGaussian {s : ℝ} (hs : 0 < s) (u v : ℂ) :
    (∫ z : ℂ,
      Complex.exp (-(s : ℂ) * (‖z‖ : ℂ) ^ 2 + u * z + v * conj z)) =
      (Real.pi / s : ℂ) * Complex.exp (u * v / s) := by
  let f : (Fin 2 → ℝ) → ℂ := fun x =>
    Complex.exp (-(s : ℂ) * ∑ i, (x i : ℂ) ^ 2 +
      ∑ i, (![u + v, (u - v) * Complex.I] i) * (x i : ℂ))
  have he (z : ℂ) :
      Complex.exp (-(s : ℂ) * (‖z‖ : ℂ) ^ 2 + u * z + v * conj z) =
        f (Complex.measurableEquivPi z) := by
    congr 1
    simp only [Complex.measurableEquivPi_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa only [add_assoc] using complexGaussian_exponent_reIm s u v z
  simp_rw [he]
  rw [Complex.volume_preserving_equiv_pi.integral_comp
    Complex.measurableEquivPi.measurableEmbedding]
  change (∫ x : Fin 2 → ℝ,
    Complex.exp (-(s : ℂ) * ∑ i, (x i : ℂ) ^ 2 +
      ∑ i, (![u + v, (u - v) * Complex.I] i) * (x i : ℂ))) = _
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add (by simpa using hs)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, div_self (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

 theorem complexGaussian_real_specialization (s : ℝ) (w z : ℂ) :
    Complex.exp (-(s : ℂ) * (‖z‖ : ℂ) ^ 2 + conj w * z + w * conj z) =
      (Real.exp (-s * ‖z‖ ^ 2 + 2 * (conj z * w).re) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  rw [add_assoc]
  congr 1
  have hc := Complex.add_conj (conj z * w)
  simp only [map_mul, starRingEnd_self_apply] at hc
  simpa only [mul_comm, add_comm, Complex.ofReal_mul, Complex.ofReal_ofNat] using hc

/-- The positive real scalar Gaussian is integrable for every displacement. -/
theorem integrable_realGaussian {s : ℝ} (hs : 0 < s) (w : ℂ) :
    Integrable (fun z : ℂ => Real.exp (-s * ‖z‖ ^ 2 + 2 * (conj z * w).re)) := by
  have hi := Complex.reCLM.integrable_comp (integrable_complexGaussian hs (conj w) w)
  simpa only [Function.comp_apply, Complex.reCLM_apply,
    complexGaussian_real_specialization, Complex.ofReal_re] using hi

/-- Exact displaced real Gaussian integral for ordinary complex volume. -/
theorem integral_realGaussian {s : ℝ} (hs : 0 < s) (w : ℂ) :
    (∫ z : ℂ, Real.exp (-s * ‖z‖ ^ 2 + 2 * (conj z * w).re)) =
      Real.pi / s * Real.exp (‖w‖ ^ 2 / s) := by
  have h := integral_complexGaussian hs (conj w) w
  simp_rw [complexGaussian_real_specialization] at h
  rw [integral_complex_ofReal] at h
  have hn : conj w * w = (‖w‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hn] at h
  simp only [← Complex.ofReal_div, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

end CVQKD.Components


