-- Prove2me | Definitions.hex_1d.hex_86.Def_CVQKD_Components_ClassicalLaw
-- name    : CVQKD_Components_ClassicalLaw
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:13.580519+00:00
-- url     : https://prove2.me/theorems/1d86d70a-bc79-5a9f-8185-48c6dd59e375
-- title:
--   CVQKD definitions for Components / ClassicalLaw
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ClassicalLaw` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The actual unaccepted joint classical output law, obtained from the original full retained-Eve optical integral. The covariance expressions are identified with this output, without assuming a Gaussian family or discarding Eve. Specifically, it provides `componentDensity_trace_eq_classicalDensity`, `classical_exponent_eq_precision`, `eliminated_exponent_eq_precision`, `precisionExponent`, `scalar_classical_eq_precision`, `scalar_eliminated_eq_precision` (6 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ClassicalLaw` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/ClassicalLaw.lean#L16-L122

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_77.hex_a3.Def_CVQKD_Components_RetainedKernelIntegral
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The actual unaccepted joint classical output law, obtained from the original
full retained-Eve optical integral. The covariance expressions are identified
with this output, without assuming a Gaussian family or discarding Eve. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

 def precisionExponent (Λ : ParameterMatrix) (x y : ℂ) : ℝ :=
  -alicePrecision Λ * ‖x‖ ^ 2 - bobPrecision Λ * ‖y‖ ^ 2 +
    2 * (precisionCorrelation Λ * conj x * y).re

 theorem eliminated_exponent_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (x y : ℂ) :
    honestExponent Λ x y + (‖Λ 1 0 * y‖ ^ 2 +
      ‖Λ 0 1 * conj x + Λ 1 1 * conj (Λ 1 0 * y)‖ ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) =
      precisionExponent Λ x y := by
  change honestExponent Λ x y + (‖Λ 1 0 * y‖ ^ 2 +
      ‖Λ 0 1 * conj x + Λ 1 1 * conj (Λ 1 0 * y)‖ ^ 2 / evePairGap Λ) = _
  unfold precisionExponent honestExponent alicePrecision bobPrecision precisionCorrelation
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp [(evePairGap_pos Λ hΛ).ne']
  unfold evePairGap
  simp only [Complex.sq_norm, Complex.normSq_apply]
  ring

 theorem classical_exponent_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (x y : ℂ) :
    -‖y‖ ^ 2 / bobVariance Λ -
      ‖x - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) * y‖ ^ 2 /
        schurVariance Λ = precisionExponent Λ x y := by
  rw [conditionalShift_eq_precision Λ hΛ, bobVariance_eq_precision Λ hΛ,
    schurVariance_eq_inv_alicePrecision Λ hΛ]
  have he := precisionDeterminant_eq Λ hΛ
  unfold precisionExponent
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp [(alicePrecision_pos Λ hΛ).ne', (precisionDeterminant_pos Λ hΛ).ne']
  simp only [Complex.sq_norm, Complex.normSq_apply] at he
  nlinarith

 theorem scalar_classical_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (x y : ℂ) :
    scalarGaussianDensity (bobVariance Λ) y *
      scalarGaussianDensity (schurVariance Λ)
        (x - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) * y) =
      precisionDeterminant Λ / Real.pi ^ 2 * Real.exp (precisionExponent Λ x y) := by
  have hc : (Real.pi * bobVariance Λ)⁻¹ * (Real.pi * schurVariance Λ)⁻¹ =
      precisionDeterminant Λ / Real.pi ^ 2 := by
    calc
      _ = (1 / (bobVariance Λ * schurVariance Λ)) / Real.pi ^ 2 := by
        simp only [mul_inv_rev, div_eq_mul_inv, pow_two]
        ring
      _ = _ := by rw [inv_bobVariance_mul_schurVariance Λ hΛ]
  have he : -‖y‖ ^ 2 / bobVariance Λ +
      -‖x - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) * y‖ ^ 2 /
        schurVariance Λ = precisionExponent Λ x y := by
    simpa only [neg_div, sub_eq_add_neg] using classical_exponent_eq_precision Λ hΛ x y
  unfold scalarGaussianDensity
  calc
    _ = ((Real.pi * bobVariance Λ)⁻¹ * (Real.pi * schurVariance Λ)⁻¹) *
        Real.exp (-‖y‖ ^ 2 / bobVariance Λ +
          -‖x - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) * y‖ ^ 2 /
            schurVariance Λ) := by simp only [Real.exp_add]; ring
    _ = _ := by rw [hc, he]

 theorem scalar_eliminated_eq_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (x y : ℂ) :
    (normalizingDeterminant Λ / Real.pi ^ 4) * Real.exp (honestExponent Λ x y) *
      ((Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) *
        Real.exp (‖Λ 1 0 * y‖ ^ 2 +
          ‖Λ 0 1 * conj x + Λ 1 1 * conj (Λ 1 0 * y)‖ ^ 2 /
            (1 - ‖Λ 1 1‖ ^ 2))) =
      precisionDeterminant Λ / Real.pi ^ 2 * Real.exp (precisionExponent Λ x y) := by
  have hc : (normalizingDeterminant Λ / Real.pi ^ 4) *
      (Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) = precisionDeterminant Λ / Real.pi ^ 2 := by
    unfold precisionDeterminant evePairGap
    field_simp [Real.pi_ne_zero]
  calc
    _ = ((normalizingDeterminant Λ / Real.pi ^ 4) *
        (Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2))) *
        Real.exp (honestExponent Λ x y + (‖Λ 1 0 * y‖ ^ 2 +
          ‖Λ 0 1 * conj x + Λ 1 1 * conj (Λ 1 0 * y)‖ ^ 2 /
            (1 - ‖Λ 1 1‖ ^ 2))) := by simp only [Real.exp_add]; ring
    _ = _ := by rw [hc, eliminated_exponent_eq_precision Λ hΛ x y]

/-- The exact pointwise ordinary-volume law of the original full unaccepted
joint output. The retained Eve system is traced only after the genuine optical
integral has been evaluated, and every original matrix-ball parameter is covered. -/
theorem componentDensity_trace_eq_classicalDensity (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (z : Records n) :
    realTrace (componentDensity n Set.univ Λ z) = classicalDensity n Λ z := by
  rw [componentDensity_trace_product n hn Λ hΛ (eveEntry_norm_sq_lt_one Λ hΛ) z,
    classicalDensity_eq_prod]
  have hp : (Real.pi ^ (4 * n))⁻¹ * (normalizingDeterminant Λ ^ n * honestFactor n Λ z) *
      (∏ r : Fin n, (Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) *
        Real.exp (‖Λ 1 0 * z.2 r‖ ^ 2 +
          ‖Λ 0 1 * conj (z.1 r) + Λ 1 1 * conj (Λ 1 0 * z.2 r)‖ ^ 2 /
            (1 - ‖Λ 1 1‖ ^ 2))) =
      ∏ r : Fin n, (normalizingDeterminant Λ / Real.pi ^ 4) *
        Real.exp (honestExponent Λ (z.1 r) (z.2 r)) *
          ((Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) *
            Real.exp (‖Λ 1 0 * z.2 r‖ ^ 2 +
              ‖Λ 0 1 * conj (z.1 r) + Λ 1 1 * conj (Λ 1 0 * z.2 r)‖ ^ 2 /
                (1 - ‖Λ 1 1‖ ^ 2))) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, honestFactor, div_pow, pow_mul]
    ring
  rw [hp]
  apply Finset.prod_congr rfl
  intro r hr
  rw [scalar_eliminated_eq_precision Λ hΛ, scalar_classical_eq_precision Λ hΛ]

end CVQKD.Components


