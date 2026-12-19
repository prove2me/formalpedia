-- Prove2me | Definitions.hex_a6.hex_f3.Def_CVQKD_Components_OpticalKernel
-- name    : CVQKD_Components_OpticalKernel
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:35.623737+00:00
-- url     : https://prove2.me/theorems/a6f30360-9eff-5908-bdb4-8ef3338bb9b6
-- title:
--   CVQKD definitions for Components / OpticalKernel
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OpticalKernel` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact optical kernels of the original full coherent family. The proof evaluates the convergent occupation-space sector series; it does not assume a Gaussian classification or an eigenvalue formula. Specifically, it provides `eval_coupling_copyMatrix`, `opticalCoherent_inner_coherentSector`, `opticalCoherent_inner_normalizedCoherent`, `opticalCoherent_inner_normalizedCoherent_norm_sq`, `opticalCoherent_inner_unnormalizedCoherent` (5 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OpticalKernel` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OpticalKernel.lean#L15-L66

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4d.hex_78.Def_CVQKD_Fock_Coupling
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Mathlib.Analysis.Complex.Trigonometric

/-! Exact optical kernels of the original full coherent family. The proof
evaluates the convergent occupation-space sector series; it does not assume
a Gaussian classification or an eigenvalue formula. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder Topology
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem eval_coupling_copyMatrix (n : ℕ) (Λ : ParameterMatrix)
    (α : Amplitudes (PhysicalModes n)) :
    MvPolynomial.eval (fun i => conj (α i)) (coupling (copyMatrix n Λ)) =
      opticalCoupling n Λ α := by
  rw [coupling_copyMatrix]
  simp [MvPolynomial.smul_eval, pairPolynomial, opticalCoupling,
    Fin.sum_univ_two, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]

theorem opticalCoherent_inner_coherentSector (n k : ℕ) (Λ : ParameterMatrix)
    (α : Amplitudes (PhysicalModes n)) :
    inner ℂ (opticalCoherent α) (coherentSector n k Λ) =
      (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * opticalCoupling n Λ α ^ k / k.factorial := by
  rw [coherentSector, inner_smul_right, opticalCoherent_inner_polynomial,
    MvPolynomial.eval_pow, eval_coupling_copyMatrix]
  ring

theorem opticalCoherent_inner_unnormalizedCoherent (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (α : Amplitudes (PhysicalModes n)) :
    inner ℂ (opticalCoherent α) (unnormalizedCoherent n Λ) =
      (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * Complex.exp (opticalCoupling n Λ α) := by
  have hs := (hasSum_unnormalizedCoherent n hn Λ hΛ).mapL
    (innerSL ℂ (opticalCoherent α))
  simp only [innerSL_apply_apply, opticalCoherent_inner_coherentSector] at hs
  have he := (NormedSpace.expSeries_div_hasSum_exp (opticalCoupling n Λ α)).mul_left
    (Real.exp (-‖α‖ ^ 2 / 2) : ℂ)
  simp only [← Complex.exp_eq_exp_ℂ, ← mul_div_assoc] at he
  exact hs.unique he

/-- Full occupation-space overlap with every ordinary optical coherent bra. -/
theorem opticalCoherent_inner_normalizedCoherent (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (α : Amplitudes (PhysicalModes n)) :
    inner ℂ (opticalCoherent α) (normalizedCoherent n Λ) =
      opticalGaussianAmplitude n Λ α := by
  rw [normalizedCoherent, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    opticalCoherent_inner_unnormalizedCoherent n hn Λ hΛ]
  exact (mul_assoc _ _ _).symm

/-- Exact full optical Husimi weight; opticalMeasure supplies pi^(-4n). -/
theorem opticalCoherent_inner_normalizedCoherent_norm_sq (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (α : Amplitudes (PhysicalModes n)) :
    ‖inner ℂ (opticalCoherent α) (normalizedCoherent n Λ)‖ ^ 2 =
      normalizingDeterminant Λ ^ n *
        Real.exp (-‖α‖ ^ 2 + 2 * (opticalCoupling n Λ α).re) := by
  rw [opticalCoherent_inner_normalizedCoherent n hn Λ hΛ]
  simp only [opticalGaussianAmplitude, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.norm_exp, coherentPrefactor_sq n Λ hΛ,
    ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

end CVQKD.Components


