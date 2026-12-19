-- Prove2me | Definitions.hex_77.hex_a3.Def_CVQKD_Components_RetainedKernelIntegral
-- name    : CVQKD_Components_RetainedKernelIntegral
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:37.30008+00:00
-- url     : https://prove2.me/theorems/77a3c12c-15d4-5087-8cfe-0a279a856bdd
-- title:
--   CVQKD definitions for Components / RetainedKernelIntegral
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.RetainedKernelIntegral` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact integration of the original full retained-Eve optical kernel. The scalar factors are derived from the unchanged occupation-space ket. Specifically, it provides `componentDensity_trace_opticalIntegral`, `componentDensity_trace_product`, `fullOpticalWeight_factorization`, `honestExponent`, `honestFactor`, `full_exponent_split` (6 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.RetainedKernelIntegral` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/RetainedKernelIntegral.lean#L14-L96

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_a6.hex_f3.Def_CVQKD_Components_OpticalKernel
import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_3d.hex_ca.Def_CVQKD_Components_ProductGaussianIntegral
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_62.hex_7a.Def_CVQKD_Components_TwoModeGaussianIntegral
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Exact integration of the original full retained-Eve optical kernel.
The scalar factors are derived from the unchanged occupation-space ket. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def honestExponent (Λ : ParameterMatrix) (x y : ℂ) : ℝ :=
  -‖x‖ ^ 2 - ‖y‖ ^ 2 + 2 * (Λ 0 0 * conj x * y).re

def honestFactor (n : ℕ) (Λ : ParameterMatrix) (z : Records n) : ℝ :=
  ∏ r : Fin n, Real.exp (honestExponent Λ (z.1 r) (z.2 r))

 theorem full_exponent_split (n : ℕ) (Λ : ParameterMatrix)
    (z : Records n) (β : Amplitudes (ABModes n)) :
    -‖fullAmplitude n (recordAmplitude n z.1 z.2) β‖ ^ 2 +
        2 * (opticalCoupling n Λ (fullAmplitude n (recordAmplitude n z.1 z.2) β)).re =
      ∑ r : Fin n,
        (honestExponent Λ (z.1 r) (z.2 r) +
          (-‖β (r,0)‖ ^ 2 - ‖β (r,1)‖ ^ 2 +
            2 * ((Λ 0 1 * conj (z.1 r)) * conj (β (r,0)) +
              (Λ 1 0 * z.2 r) * conj (β (r,1)) +
              Λ 1 1 * conj (β (r,0)) * conj (β (r,1))).re)) := by
  rw [fullAmplitude_norm_sq, recordAmplitude_norm_sq, opticalCoupling_full_record]
  have he (r : Fin n) :
      honestExponent Λ (z.1 r) (z.2 r) +
        (-‖β (r,0)‖ ^ 2 - ‖β (r,1)‖ ^ 2 +
          2 * ((Λ 0 1 * conj (z.1 r)) * conj (β (r,0)) +
            (Λ 1 0 * z.2 r) * conj (β (r,1)) +
            Λ 1 1 * conj (β (r,0)) * conj (β (r,1))).re) =
        -‖z.1 r‖ ^ 2 - ‖z.2 r‖ ^ 2 - ‖β (r,0)‖ ^ 2 - ‖β (r,1)‖ ^ 2 +
          2 * (Λ 0 0 * conj (z.1 r) * z.2 r +
            Λ 0 1 * conj (z.1 r) * conj (β (r,0)) +
            Λ 1 0 * conj (β (r,1)) * z.2 r +
            Λ 1 1 * conj (β (r,1)) * conj (β (r,0))).re := by
    simp only [honestExponent, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [he]
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.add_re, Complex.re_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 1
  ring

theorem fullOpticalWeight_factorization (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (z : Records n) (β : Amplitudes (ABModes n)) :
    ‖opticalGaussianAmplitude n Λ
      (fullAmplitude n (recordAmplitude n z.1 z.2) β)‖ ^ 2 =
      (normalizingDeterminant Λ ^ n * honestFactor n Λ z) *
        ∏ r : Fin n, twoModeGaussian (Λ 0 1 * conj (z.1 r)) (Λ 1 0 * z.2 r)
          (Λ 1 1) (β (r,0)) (β (r,1)) := by
  rw [← opticalCoherent_inner_normalizedCoherent n hn Λ hΛ,
    opticalCoherent_inner_normalizedCoherent_norm_sq n hn Λ hΛ,
    full_exponent_split, Real.exp_sum]
  simp only [Real.exp_add, Finset.prod_mul_distrib, honestFactor, twoModeGaussian]
  ring

/-- Exact partial-trace identity obtained by ordinary optical Parseval on
the entire retained canonical copy. -/
theorem componentDensity_trace_opticalIntegral (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (z : Records n) :
    realTrace (componentDensity n Set.univ Λ z) =
      (Real.pi ^ (4 * n))⁻¹ * ∫ β : Amplitudes (ABModes n),
        ‖opticalGaussianAmplitude n Λ
          (fullAmplitude n (recordAmplitude n z.1 z.2) β)‖ ^ 2 := by
  have hi := integral_opticalAmplitude_norm_sq_volume (retainedVector n Λ z)
  simp only [opticalAmplitude, retainedVector_opticalKernel n hn Λ hΛ,
    ABModes, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm n 2] at hi
  rw [componentDensity_univ_trace, hi]
  rw [show 4 * n = 2 * n + 2 * n by omega, pow_add]
  field_simp

/-- The fully evaluated Eve integral, before rewriting finite matrix entries
as covariance parameters. The last entry condition is discharged by the
matrix-ball algebra when this helper is applied to the actual endpoint. -/
theorem componentDensity_trace_product (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hh : ‖Λ 1 1‖ ^ 2 < 1) (z : Records n) :
    realTrace (componentDensity n Set.univ Λ z) =
      (Real.pi ^ (4 * n))⁻¹ * (normalizingDeterminant Λ ^ n * honestFactor n Λ z) *
        ∏ r : Fin n, (Real.pi ^ 2 / (1 - ‖Λ 1 1‖ ^ 2)) *
          Real.exp (‖Λ 1 0 * z.2 r‖ ^ 2 +
            ‖Λ 0 1 * conj (z.1 r) + Λ 1 1 * conj (Λ 1 0 * z.2 r)‖ ^ 2 /
              (1 - ‖Λ 1 1‖ ^ 2)) := by
  rw [componentDensity_trace_opticalIntegral n hn Λ hΛ]
  simp_rw [fullOpticalWeight_factorization n hn Λ hΛ]
  rw [integral_const_mul, integral_productTwoModeGaussian _ _ _ hh]
  ring

end CVQKD.Components


