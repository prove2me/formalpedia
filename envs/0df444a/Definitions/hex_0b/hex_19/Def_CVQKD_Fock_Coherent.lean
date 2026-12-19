-- Prove2me | Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
-- name    : CVQKD_Fock_Coherent
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:08:18.39379+00:00
-- url     : https://prove2.me/theorems/0b193b1c-c070-5884-9432-8b81c31ade3a
-- title:
--   CVQKD definitions for Fock / Coherent
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.Coherent` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Actual analytic coherent-vector assembly in physical occupation coordinates. The finite-sector kernel is imported as a checked theorem. All convergence and normalization inputs are derived from the actual matrix-ball domain. Specifically, it provides `coherentPairDegree`, `coherentPrefactor`, `coherentPrefactor_sq`, `coherentSector_pairDegree`, `hasSum_coherentSector_norm_sq`, `hasSum_kernelCoeff_self`, `hasSum_unnormalizedCoherent`, `normalizedCoherent`, `summable_coherentSector`, `tendsto_unnormalizedCoherent`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.Coherent` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Coherent.lean#L17-L120

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/
noncomputable section
open scoped BigOperators ComplexOrder Topology
open Matrix Filter
namespace CVQKD.Fock
open FockKernelSeries

theorem hasSum_kernelCoeff_self (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    HasSum (kernelCoeff n (A.conjTranspose * A).trace (A.conjTranspose * A).det)
      ((normalizingDeterminant A : ℂ)⁻¹ ^ n) := by
  have hx : ‖(singularSquareX A : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ singularSquareX A from squaredSingularValue_nonneg A 0)]
    exact squaredSingularValue_lt_one A hA 0
  have hy : ‖(singularSquareY A : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ singularSquareY A from squaredSingularValue_nonneg A 1)]
    exact squaredSingularValue_lt_one A hA 1
  rw [trace_conjTranspose_mul_self_singularSquares, det_conjTranspose_mul_self_singularSquares]
  simpa only [normalizingDeterminant, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one] using hasSum_kernelCoeff_roots_of_pos hn hx hy

/-- Pair degree is used only to organize the even physical occupation sectors. -/
def coherentPairDegree {n : ℕ} (d : Occupation (PhysicalModes n)) : ℕ := d.degree / 2

theorem coherentSector_pairDegree (n k : ℕ) (A : ParameterMatrix)
    (d : Occupation (PhysicalModes n)) (hd : coherentPairDegree d ≠ k) :
    coherentSector n k A d = 0 := by
  by_contra h
  have hs := coherentSector_support_degree n k A d h
  apply hd
  unfold coherentPairDegree
  omega

/-- The actual full vector in physical occupation coordinates. -/
def unnormalizedCoherent (n : ℕ) (A : ParameterMatrix) : Space (PhysicalModes n) :=
  ∑' k, coherentSector n k A

/-- The literal positive determinant prefactor `(sqrt det(I-AA†))^n`. -/
def coherentPrefactor (n : ℕ) (A : ParameterMatrix) : ℝ :=
  (Real.sqrt (normalizingDeterminant A)) ^ n

def normalizedCoherent (n : ℕ) (A : ParameterMatrix) : Space (PhysicalModes n) :=
  coherentPrefactor n A • unnormalizedCoherent n A

theorem hasSum_coherentSector_norm_sq (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    HasSum (fun k => ‖coherentSector n k A‖ ^ 2) ((normalizingDeterminant A)⁻¹ ^ n) := by
  have h := Complex.hasSum_re (hasSum_kernelCoeff_self n hn A hA)
  have hcoeff (k : ℕ) :
      (kernelCoeff n (A.conjTranspose * A).trace (A.conjTranspose * A).det k).re =
        ‖coherentSector n k A‖ ^ 2 := by
    rw [← coherentSector_inner_kernelCoeff]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (coherentSector n k A)).symm
  have hvalue : (((normalizingDeterminant A : ℂ)⁻¹ ^ n)).re =
      (normalizingDeterminant A)⁻¹ ^ n := by norm_cast
  simpa only [hcoeff, hvalue] using h

theorem summable_coherentSector (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) : Summable (coherentSector n · A) :=
  summable_of_occupation_degree coherentPairDegree _ (coherentSector_pairDegree n · A)
    (hasSum_coherentSector_norm_sq n hn A hA).summable

/-- The finite exponential sector sum converges to the actual full vector. -/
theorem hasSum_unnormalizedCoherent (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    HasSum (coherentSector n · A) (unnormalizedCoherent n A) :=
  (summable_coherentSector n hn A hA).hasSum

theorem tendsto_unnormalizedCoherent (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    Tendsto (fun K => ∑ k ∈ Finset.range K, coherentSector n k A) atTop
      (𝓝 (unnormalizedCoherent n A)) :=
  (hasSum_unnormalizedCoherent n hn A hA).tendsto_sum_nat

theorem coherentPrefactor_sq (n : ℕ) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    coherentPrefactor n A ^ 2 = normalizingDeterminant A ^ n := by
  rw [coherentPrefactor, ← pow_mul, mul_comm n 2, pow_mul,
    Real.sq_sqrt (normalizingDeterminant_pos A hA).le]

end CVQKD.Fock


