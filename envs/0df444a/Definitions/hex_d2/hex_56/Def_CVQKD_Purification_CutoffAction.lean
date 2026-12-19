-- Prove2me | Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
-- name    : CVQKD_Purification_CutoffAction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:16.33427+00:00
-- url     : https://prove2.me/theorems/d2561b27-bbdf-55e4-858e-568281db70c6
-- title:
--   CVQKD definitions for Purification / CutoffAction
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.CutoffAction` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `continuous_cutoffRepresentation`, `cutoffActionEquiv`, `cutoffActionLinear`, `cutoffAction_intertwines`, `cutoffAction_mul`, `cutoffAction_one`, `cutoffCoordinatesLinear`, `cutoffInclude_basis`, `cutoffRepresentation`, `cutoffUnitary`, and 2 further auxiliary declarations (12 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.CutoffAction` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/CutoffAction.lean#L10-L133

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_06.hex_e0.Def_CVQKD_Invariant_CutoffContinuity
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant Matrix
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)

def cutoffCoordinatesLinear : Space M →ₗ[ℂ] EuclideanSpace ℂ (CutoffIndex M K) where
  toFun := cutoffCoordinates M K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cutoffActionLinear (U : Matrix.unitaryGroup M ℂ) :
    EuclideanSpace ℂ (CutoffIndex M K) →ₗ[ℂ] EuclideanSpace ℂ (CutoffIndex M K) :=
  (cutoffCoordinatesLinear M K).comp
    ((secondQuantization U).toLinearMap.comp (cutoffInclude M K).toLinearMap)

theorem cutoffAction_intertwines (U : Matrix.unitaryGroup M ℂ)
    (x : EuclideanSpace ℂ (CutoffIndex M K)) :
    cutoffInclude M K (cutoffActionLinear M K U x) =
      secondQuantization U (cutoffInclude M K x) := by
  change cutoffInclude M K (cutoffCoordinates M K
    (secondQuantization U (cutoffInclude M K x))) = _
  rw [cutoffInclude_coordinates]
  have h := congrArg (fun T : Space M →L[ℂ] Space M => T (cutoffInclude M K x))
    (secondQuantization_commutes_degreeProjection U (fun q => q ≤ K))
  change secondQuantization U (photonCutoff M K (cutoffInclude M K x)) =
    photonCutoff M K (secondQuantization U (cutoffInclude M K x)) at h
  rw [photonCutoff_include] at h
  exact h.symm

theorem cutoffAction_one : cutoffActionLinear M K 1 = LinearMap.id := by
  ext x : 1
  apply (cutoffInclude M K).injective
  rw [cutoffAction_intertwines, secondQuantization_one]
  rfl

theorem cutoffAction_mul (U V : Matrix.unitaryGroup M ℂ) :
    cutoffActionLinear M K (U * V) =
      (cutoffActionLinear M K U).comp (cutoffActionLinear M K V) := by
  ext x : 1
  apply (cutoffInclude M K).injective
  simp only [LinearMap.comp_apply, cutoffAction_intertwines, secondQuantization_mul,
    ContinuousLinearMap.comp_apply]

def cutoffActionEquiv (U : Matrix.unitaryGroup M ℂ) :
    EuclideanSpace ℂ (CutoffIndex M K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CutoffIndex M K) where
  toLinearEquiv :=
    { cutoffActionLinear M K U with
      invFun := cutoffActionLinear M K U⁻¹
      left_inv := fun x => by
        change cutoffActionLinear M K U⁻¹ (cutoffActionLinear M K U x) = x
        have h := congrArg (fun L => L x) (cutoffAction_mul M K U⁻¹ U).symm
        simpa only [inv_mul_cancel, cutoffAction_one, LinearMap.id_apply,
          LinearMap.comp_apply] using h
      right_inv := fun x => by
        change cutoffActionLinear M K U (cutoffActionLinear M K U⁻¹ x) = x
        have h := congrArg (fun L => L x) (cutoffAction_mul M K U U⁻¹).symm
        simpa only [mul_inv_cancel, cutoffAction_one, LinearMap.id_apply,
          LinearMap.comp_apply] using h }
  norm_map' := fun x => by
    change ‖cutoffActionLinear M K U x‖ = ‖x‖
    rw [← (cutoffInclude M K).norm_map, cutoffAction_intertwines]
    change ‖secondQuantizationEquiv U (cutoffInclude M K x)‖ = ‖x‖
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

def cutoffUnitary (U : Matrix.unitaryGroup M ℂ) : Matrix.unitaryGroup (CutoffIndex M K) ℂ :=
  ⟨LinearMap.toMatrix (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).toBasis
      (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).toBasis (cutoffActionLinear M K U),
    (cutoffActionEquiv M K U).toMatrix_mem_unitaryGroup
      (EuclideanSpace.basisFun (CutoffIndex M K) ℂ)
      (EuclideanSpace.basisFun (CutoffIndex M K) ℂ)⟩

theorem cutoffInclude_basis (a : CutoffIndex M K) :
    cutoffInclude M K (EuclideanSpace.basisFun (CutoffIndex M K) ℂ a) =
      occupationKet a.val := by
  rw [cutoffInclude_eq_sum]
  simp [EuclideanSpace.basisFun_apply]

theorem cutoffUnitary_apply (U : Matrix.unitaryGroup M ℂ) (a b : CutoffIndex M K) :
    cutoffUnitary M K U a b = secondQuantization U (occupationKet b.val) a.val := by
  simp only [cutoffUnitary, LinearMap.toMatrix_apply]
  change secondQuantization U (cutoffInclude M K
    (EuclideanSpace.basisFun (CutoffIndex M K) ℂ b)) a.val = _
  rw [cutoffInclude_basis]

theorem cutoffUnitary_mulVec (U : Matrix.unitaryGroup M ℂ)
    (x : EuclideanSpace ℂ (CutoffIndex M K)) :
    (cutoffUnitary M K U).val *ᵥ (x : CutoffIndex M K → ℂ) =
      (cutoffActionLinear M K U x : CutoffIndex M K → ℂ) := by
  convert! LinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).toBasis
    (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).toBasis
    (cutoffActionLinear M K U) x using 1

def cutoffRepresentation : Matrix.unitaryGroup M ℂ →* Matrix.unitaryGroup (CutoffIndex M K) ℂ where
  toFun := cutoffUnitary M K
  map_one' := by
    apply Subtype.ext
    change LinearMap.toMatrix _ _ (cutoffActionLinear M K 1) = 1
    rw [cutoffAction_one, LinearMap.toMatrix_id]
  map_mul' U V := by
    apply Subtype.ext
    change LinearMap.toMatrix _ _ (cutoffActionLinear M K (U * V)) = _
    rw [cutoffAction_mul, LinearMap.toMatrix_comp _
      (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).toBasis]
    rfl

theorem continuous_cutoffRepresentation : Continuous (cutoffRepresentation M K) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  change Continuous (fun U : Matrix.unitaryGroup M ℂ => cutoffUnitary M K U a b)
  simp_rw [cutoffUnitary_apply]
  exact ((lp.evalCLM ℂ (fun _ : Occupation M => ℂ) 2 a.val).continuous).comp
    (continuous_secondQuantization_ket b.val)

end CVQKD.Purification


