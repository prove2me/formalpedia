-- Prove2me | Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
-- name    : Section4_EisensteinDecomposition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:49:03.328246+00:00
-- url     : https://prove2.me/theorems/44f5f78a-e803-5a1a-b443-cd95f3cef6ca
-- title:
--   Eisenstein Decomposition
-- statement:
--   Definitions and structural lemmas for Eisenstein Decomposition, from Paul Jenkins (jenkins-byu/nonnegativity-cutoffs-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Nonnegativity cutoffs for level-one real modular forms development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Theorems.hex_a6.hex_1b.Thm_Section4_RealForms_NormalizedRealModularForm_coeff_zero
import Theorems.hex_17.hex_00.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffContinuous_apply
import Theorems.hex_c8.hex_b5.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffLinear_apply
import Theorems.hex_26.hex_13.Thm_Section4_RealForms_RealCuspForm_Coordinates_ofForm_toForm
import Theorems.hex_7f.hex_74.Thm_Section4_RealForms_RealCuspForm_Coordinates_toForm_ofForm
import Theorems.hex_61.hex_eb.Thm_Section4_RealForms_RealCuspForm_coe_toRealModularForm
import Theorems.hex_bb.hex_31.Thm_Section4_RealForms_RealCuspForm_coeff_toRealModularForm
import Theorems.hex_9b.hex_59.Thm_Section4_RealForms_RealCuspForm_coeff_zero
import Theorems.hex_75.hex_54.Thm_Section4_RealForms_RealCuspForm_ext
attribute [local simp] Section4.RealForms.NormalizedRealModularForm.coeff_zero
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffContinuous_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffLinear_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.ofForm_toForm
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.toForm_ofForm
attribute [local simp] Section4.RealForms.RealCuspForm.coe_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_zero


set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
namespace Section4.RealForms
open UpperHalfPlane
namespace AdmissibleWeight
theorem four_dvd {k : ℕ} (hk4 : k % 4 = 0) : 4 ∣ k :=
  Nat.dvd_of_mod_eq_zero hk4
theorem four_le {k : ℕ} (hkpos : 0 < k) (hk4 : k % 4 = 0) : 4 ≤ k :=
  Nat.le_of_dvd hkpos (four_dvd hk4)
theorem three_le {k : ℕ} (hkpos : 0 < k) (hk4 : k % 4 = 0) : 3 ≤ k :=
  (by omega : 3 ≤ 4).trans (four_le hkpos hk4)
theorem even {k : ℕ} (hk4 : k % 4 = 0) : Even k := by
  rw [even_iff_two_dvd]
  exact (by norm_num : 2 ∣ 4).trans (four_dvd hk4)
end AdmissibleWeight
namespace RealModularForm
variable {k : ℤ}
theorem qExpansion_coeff_eq_coe (f : RealModularForm k) (n : ℕ) :
    (qExpansion 1 (f : ModularForm 𝒮ℒ k)).coeff n = (coeff f n : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using f.property n
end RealModularForm
namespace EisensteinDecomposition
noncomputable def eisenstein (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0) :
    RealModularForm (k : ℤ) := by
  let hk3 : 3 ≤ k := AdmissibleWeight.three_le hkpos hk4
  let hk2 : Even k := AdmissibleWeight.even hk4
  refine ⟨ModularForm.E hk3, ?_⟩
  intro n
  rw [EisensteinSeries.E_qExpansion_coeff hk3 hk2]
  split_ifs <;> simp
@[simp] theorem eisenstein_coeff_zero (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0) :
    RealModularForm.coeff (eisenstein k hkpos hk4) 0 = 1 := by
  change ((qExpansion 1 (ModularForm.E (AdmissibleWeight.three_le hkpos hk4))).coeff 0).re = 1
  rw [EisensteinSeries.E_qExpansion_coeff_zero _ (AdmissibleWeight.even hk4)]
  simp
noncomputable def cuspDifference (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (f : NormalizedRealModularForm (k : ℤ)) : RealModularForm (k : ℤ) :=
  f.1 - eisenstein k hkpos hk4
@[simp] theorem cuspDifference_coeff (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (f : NormalizedRealModularForm (k : ℤ)) (n : ℕ) :
    RealModularForm.coeff (cuspDifference k hkpos hk4 f) n =
      NormalizedRealModularForm.coeff f n -
        RealModularForm.coeff (eisenstein k hkpos hk4) n := by
  simpa [cuspDifference, NormalizedRealModularForm.coeff] using
    map_sub (RealModularForm.coeffLinear (k := (k : ℤ)) n) f.1
      (eisenstein k hkpos hk4)
@[simp] theorem cuspDifference_coeff_zero (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) :
    RealModularForm.coeff (cuspDifference k hkpos hk4 f) 0 = 0 := by
  rw [cuspDifference_coeff, NormalizedRealModularForm.coeff_zero,
    eisenstein_coeff_zero, sub_self]
theorem cuspDifference_qExpansion_coeff_zero (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) :
    (qExpansion 1 (cuspDifference k hkpos hk4 f).1).coeff 0 = 0 := by
  rw [RealModularForm.qExpansion_coeff_eq_coe]
  simp
noncomputable def cuspPart (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (f : NormalizedRealModularForm (k : ℤ)) : RealCuspForm (k : ℤ) := by
  refine ⟨ModularForm.toCuspForm
    (cuspDifference k hkpos hk4 f).1
    (cuspDifference_qExpansion_coeff_zero k hkpos hk4 f), ?_⟩
  intro n
  exact (cuspDifference k hkpos hk4 f).property n
noncomputable def cuspCoordinates (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (f : NormalizedRealModularForm (k : ℤ)) :
    RealCuspForm.Coordinates.Space (k : ℤ) :=
  RealCuspForm.Coordinates.ofForm (k : ℤ) (cuspPart k hkpos hk4 f)
noncomputable def eisensteinCoeff (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (n : ℕ) : ℝ :=
  RealModularForm.coeff (eisenstein k hkpos hk4) n
end EisensteinDecomposition
end Section4.RealForms


