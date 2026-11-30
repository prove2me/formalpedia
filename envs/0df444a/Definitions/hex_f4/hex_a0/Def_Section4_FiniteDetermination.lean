-- Prove2me | Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
-- name    : Section4_FiniteDetermination
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:52:59.137908+00:00
-- url     : https://prove2.me/theorems/f4a0dfa7-6f84-51b0-95bb-511171ce12c2
-- title:
--   Finite Determination
-- statement:
--   Definitions and structural lemmas for Finite Determination, from Paul Jenkins (jenkins-byu/nonnegativity-cutoffs-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nonnegativity cutoffs for level-one real modular forms development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_f8.hex_8d.Thm_Section4_RealForms_EisensteinDecomposition_coordinates_to_cuspPart
import Theorems.hex_14.hex_74.Thm_Section4_RealForms_EisensteinDecomposition_cuspPart_toRealModularForm
import Theorems.hex_ab.hex_b4.Thm_Section4_RealForms_EisensteinDecomposition_eq_eisenstein_add_coordinates
import Theorems.hex_a6.hex_1b.Thm_Section4_RealForms_NormalizedRealModularForm_coeff_zero
import Theorems.hex_17.hex_00.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffContinuous_apply
import Theorems.hex_c8.hex_b5.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffLinear_apply
import Theorems.hex_26.hex_13.Thm_Section4_RealForms_RealCuspForm_Coordinates_ofForm_toForm
import Theorems.hex_7f.hex_74.Thm_Section4_RealForms_RealCuspForm_Coordinates_toForm_ofForm
import Theorems.hex_61.hex_eb.Thm_Section4_RealForms_RealCuspForm_coe_toRealModularForm
import Theorems.hex_bb.hex_31.Thm_Section4_RealForms_RealCuspForm_coeff_toRealModularForm
import Theorems.hex_9b.hex_59.Thm_Section4_RealForms_RealCuspForm_coeff_zero
import Theorems.hex_75.hex_54.Thm_Section4_RealForms_RealCuspForm_ext
import Theorems.hex_0d.hex_6c.Thm_Section4_RealForms_RealCuspForm_toRealModularForm_injective
attribute [local simp] Section4.FiniteHalfspace.mem_finiteIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_fullIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_halfspace
attribute [local simp] Section4.RealForms.EisensteinDecomposition.coordinates_to_cuspPart
attribute [local simp] Section4.RealForms.EisensteinDecomposition.cuspPart_toRealModularForm
attribute [local simp] Section4.RealForms.NormalizedRealModularForm.coeff_zero
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffContinuous_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffLinear_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.ofForm_toForm
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.toForm_ofForm
attribute [local simp] Section4.RealForms.RealCuspForm.coe_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_zero


set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
namespace Section4.RealForms
namespace FiniteDetermination
noncomputable def coefficientHalfspace (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (n : ℕ) : Set (RealCuspForm.Coordinates.Space (k : ℤ)) :=
  FiniteHalfspace.halfspace
    (EisensteinDecomposition.eisensteinCoeff k hkpos hk4)
    (RealCuspForm.Coordinates.coeffContinuous (k := (k : ℤ))) n
noncomputable def finiteNonnegativeCoordinates (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (I : Finset ℕ) :
    Set (RealCuspForm.Coordinates.Space (k : ℤ)) :=
  FiniteHalfspace.finiteIntersection
    (EisensteinDecomposition.eisensteinCoeff k hkpos hk4)
    (RealCuspForm.Coordinates.coeffContinuous (k := (k : ℤ))) I
noncomputable def nonnegativeCoordinates (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) : Set (RealCuspForm.Coordinates.Space (k : ℤ)) :=
  FiniteHalfspace.fullIntersection
    (EisensteinDecomposition.eisensteinCoeff k hkpos hk4)
    (RealCuspForm.Coordinates.coeffContinuous (k := (k : ℤ)))
@[simp] theorem mem_coefficientHalfspace (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (n : ℕ) (v : RealCuspForm.Coordinates.Space (k : ℤ)) :
    v ∈ coefficientHalfspace k hkpos hk4 n ↔
      0 ≤ EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n +
        RealCuspForm.Coordinates.coeffContinuous n v :=
  Iff.rfl
@[simp] theorem mem_finiteNonnegativeCoordinates (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (I : Finset ℕ)
    (v : RealCuspForm.Coordinates.Space (k : ℤ)) :
    v ∈ finiteNonnegativeCoordinates k hkpos hk4 I ↔
      ∀ n ∈ I, v ∈ coefficientHalfspace k hkpos hk4 n :=
  Iff.rfl
@[simp] theorem mem_nonnegativeCoordinates (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (v : RealCuspForm.Coordinates.Space (k : ℤ)) :
    v ∈ nonnegativeCoordinates k hkpos hk4 ↔
      ∀ n, v ∈ coefficientHalfspace k hkpos hk4 n :=
  Iff.rfl
noncomputable def formOfCoordinates (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (v : RealCuspForm.Coordinates.Space (k : ℤ)) :
    NormalizedRealModularForm (k : ℤ) := by
  refine ⟨EisensteinDecomposition.eisenstein k hkpos hk4 +
    RealCuspForm.toRealModularForm (RealCuspForm.Coordinates.toForm (k : ℤ) v), ?_⟩
  change RealModularForm.coeffLinear 0
    (EisensteinDecomposition.eisenstein k hkpos hk4 +
      RealCuspForm.toRealModularForm (RealCuspForm.Coordinates.toForm (k : ℤ) v)) = 1
  rw [map_add]
  simp
@[simp] theorem cuspCoordinates_formOfCoordinates (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (v : RealCuspForm.Coordinates.Space (k : ℤ)) :
    EisensteinDecomposition.cuspCoordinates k hkpos hk4
      (formOfCoordinates k hkpos hk4 v) = v := by
  apply (RealCuspForm.Coordinates.toForm (k : ℤ)).injective
  apply RealCuspForm.toRealModularForm_injective
  apply add_left_cancel (a := EisensteinDecomposition.eisenstein k hkpos hk4)
  calc
    EisensteinDecomposition.eisenstein k hkpos hk4 +
        RealCuspForm.toRealModularForm
          (RealCuspForm.Coordinates.toForm (k : ℤ)
            (EisensteinDecomposition.cuspCoordinates k hkpos hk4
              (formOfCoordinates k hkpos hk4 v))) =
      (formOfCoordinates k hkpos hk4 v).1 :=
        (EisensteinDecomposition.eq_eisenstein_add_coordinates k hkpos hk4
          (formOfCoordinates k hkpos hk4 v)).symm
    _ = EisensteinDecomposition.eisenstein k hkpos hk4 +
        RealCuspForm.toRealModularForm
          (RealCuspForm.Coordinates.toForm (k : ℤ) v) := rfl
@[simp] theorem formOfCoordinates_cuspCoordinates (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) :
    formOfCoordinates k hkpos hk4
      (EisensteinDecomposition.cuspCoordinates k hkpos hk4 f) = f := by
  apply Subtype.ext
  exact (EisensteinDecomposition.eq_eisenstein_add_coordinates k hkpos hk4 f).symm
noncomputable def normalizedFormsEquivCoordinates (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    NormalizedRealModularForm (k : ℤ) ≃ RealCuspForm.Coordinates.Space (k : ℤ) where
  toFun := EisensteinDecomposition.cuspCoordinates k hkpos hk4
  invFun := formOfCoordinates k hkpos hk4
  left_inv := formOfCoordinates_cuspCoordinates k hkpos hk4
  right_inv := cuspCoordinates_formOfCoordinates k hkpos hk4
end FiniteDetermination
end Section4.RealForms


