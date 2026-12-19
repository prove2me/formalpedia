-- Prove2me | solution 1 for CVQKD.Heterodyne.secondQuantization_opticalCoherent
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:38.514705+00:00
-- url     : https://prove2.me/submissions/70da01a2-ef97-4b92-bf5d-2cb6c86409f2

import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_08.hex_95.Thm_CVQKD_Invariant_eval_linearSubstitution

noncomputable section

section
/-! Actual ordinary-coherent covariance for the physical passive action.
Both honest records transform by U because the second recorded amplitude is
complex conjugated before forming the optical ket. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open Matrix MvPolynomial
namespace CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Invariant CVQKD.Purification CVQKD.VirtualSymmetry

variable {M : Type*} [Fintype M] [DecidableEq M]

private theorem inverse_transpose_conj (U : Matrix.unitaryGroup M ℂ) (α : Amplitudes M) :
    (U⁻¹ : Matrix.unitaryGroup M ℂ).val.transpose *ᵥ (fun i => conj (α i)) =
      fun i => conj (unitaryAmplitude M U α i) := by
  ext i
  simp only [unitaryAmplitude_apply, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    map_sum, map_mul, RCLike.star_def]
end CVQKD.Heterodyne
end

/-! Actual ordinary-coherent covariance for the physical passive action.
Both honest records transform by U because the second recorded amplitude is
complex conjugated before forming the optical ket. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open Matrix MvPolynomial
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Invariant CVQKD.Purification CVQKD.VirtualSymmetry
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem solution (U : Matrix.unitaryGroup M ℂ) (α : Amplitudes M) :
    secondQuantization U (opticalCoherent α) = opticalCoherent (unitaryAmplitude M U α) := by
  apply ext_inner_right ℂ
  intro v
  refine polynomialVector_denseRange.induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  have hu : secondQuantization U
      (secondQuantization U⁻¹ (polynomialVector p)) = polynomialVector p := by
    have h := congrArg (fun L : Space M →L[ℂ] Space M => L (polynomialVector p))
      (secondQuantization_mul U U⁻¹).symm
    simpa using h
  calc
    inner ℂ (secondQuantization U (opticalCoherent α)) (polynomialVector p) =
        inner ℂ (opticalCoherent α) (secondQuantization U⁻¹ (polynomialVector p)) := by
      conv_lhs => rw [← hu]
      exact secondQuantization_inner U _ _
    _ = inner ℂ (opticalCoherent (unitaryAmplitude M U α)) (polynomialVector p) := by
      rw [secondQuantization_polynomial, opticalCoherent_inner_polynomial,
        opticalCoherent_inner_polynomial, eval_linearSubstitution, inverse_transpose_conj,
        (unitaryAmplitude M U).norm_map]
