-- Prove2me | Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
-- name    : CVQKD_Heterodyne_CoefficientMoments
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:00.859202+00:00
-- url     : https://prove2.me/theorems/1d6c839f-dec3-50f3-9092-c71ed03b375a
-- title:
--   CVQKD definitions for Heterodyne / CoefficientMoments
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Heterodyne.CoefficientMoments` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. # Lebesgue orthogonality of the actual optical coherent coefficients The amplitudes carry their Euclidean Hilbert norm and ordinary complex volume. The result includes all occupations, without a finite-energy truncation. Specifically, it provides `integrable_opticalCoeff_inner`, `integral_opticalCoeff_inner`, `opticalCoeff_conj_mul_prod`, `prod_moment_diagonal` (4 declarations in total).
--
--   Mathematically, these definitions belong to the continuous heterodyne measurement operators, Gaussian kernels, and moment identities layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Heterodyne.CoefficientMoments` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/CoefficientMoments.lean#L22-L89

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_21.hex_a2.Def_CVQKD_Heterodyne_GaussianMoments
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-!
# Lebesgue orthogonality of the actual optical coherent coefficients

The amplitudes carry their Euclidean Hilbert norm and ordinary complex volume.
The result includes all occupations, without a finite-energy truncation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace CVQKD.Heterodyne
open CVQKD.Fock

variable {M : Type*} [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
theorem opticalCoeff_conj_mul_prod (α : Amplitudes M) (d e : Occupation M) :
    conj (opticalCoeff α d) * opticalCoeff α e =
      (∏ i, gaussianMonomial (d i) (e i) (α i)) /
        ((occupationWeight d : ℂ) * (occupationWeight e : ℂ)) := by
  have hg : (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) =
      ∏ i, (Real.exp (-‖α i‖ ^ 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have he : -‖α‖ ^ 2 / 2 + -‖α‖ ^ 2 / 2 = ∑ i, -‖α i‖ ^ 2 := by
      rw [Finset.sum_neg_distrib, ← PiLp.norm_sq_eq_of_L2]
      ring
    rw [he, Real.exp_sum]
    push_cast
    rfl
  simp only [opticalCoeff, exponentialCoeff, map_mul, map_div₀,
    Complex.conj_ofReal, map_prod, map_pow, gaussianMonomial]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  calc
    _ = ((Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖α‖ ^ 2 / 2) : ℂ)) *
      ((∏ i, conj (α i) ^ d i) * (∏ i, α i ^ e i)) /
        ((occupationWeight d : ℂ) * (occupationWeight e : ℂ)) := by ring
    _ = _ := by rw [hg]; ring

omit [DecidableEq M] in
/-- Absolute integrability of every pair of actual optical occupation coefficients. -/
theorem integrable_opticalCoeff_inner (d e : Occupation M) :
    Integrable (fun α : Amplitudes M => conj (opticalCoeff α d) * opticalCoeff α e) volume := by
  simp_rw [opticalCoeff_conj_mul_prod]
  have hp : Integrable (fun α : M → ℂ => ∏ i, gaussianMonomial (d i) (e i) (α i)) volume :=
    Integrable.fintype_prod (fun i => integrable_gaussianMonomial (d i) (e i))
  have h := (CVQKD.VirtualSymmetry.complex_volume_preserving_ofLp M).integrable_comp_of_integrable hp
  exact h.div_const _

omit [DecidableEq M] in
 theorem prod_moment_diagonal (d : Occupation M) :
    (∏ i, (Real.pi : ℂ) * ((d i).factorial : ℂ)) /
        ((occupationWeight d : ℂ) * (occupationWeight d : ℂ)) =
      (Real.pi : ℂ) ^ Fintype.card M := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, occupationWeight_mul_self,
    occupationFactorial_prod]
  push_cast
  have hfac : (∏ i, ((d i).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (Nat.factorial_ne_zero (d i)))
  exact mul_div_cancel_right₀ _ hfac

/-- Exact Lebesgue orthogonality, with the unnormalized volume factor `π^|M|`. -/
theorem integral_opticalCoeff_inner (d e : Occupation M) :
    (∫ α : Amplitudes M, conj (opticalCoeff α d) * opticalCoeff α e) =
      if d = e then (Real.pi : ℂ) ^ Fintype.card M else 0 := by
  simp_rw [opticalCoeff_conj_mul_prod]
  rw [integral_div]
  have hp := (CVQKD.VirtualSymmetry.complex_volume_preserving_ofLp M).integral_comp
    (MeasurableEquiv.toLp 2 (M → ℂ)).symm.measurableEmbedding
    (fun α : M → ℂ => ∏ i, gaussianMonomial (d i) (e i) (α i))
  change (∫ α : Amplitudes M, ∏ i, gaussianMonomial (d i) (e i) (α i)) = _ at hp
  rw [hp, integral_fintype_prod_volume_eq_prod]
  simp_rw [integral_gaussianMonomial]
  by_cases h : d = e
  · subst e
    simp only [ite_true]
    exact prod_moment_diagonal d
  · rw [if_neg h]
    have hi : ∃ i, d i ≠ e i := by
      by_contra hn
      push Not at hn
      exact h (Finsupp.ext hn)
    obtain ⟨i, hi⟩ := hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_div]

end CVQKD.Heterodyne


