-- Prove2me | solution 1 for Section4.RealForms.FiniteDetermination.cuspCoordinates_mem_nonnegativeCoordinates_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:02:22.259069+00:00
-- url     : https://prove2.me/submissions/54c2fd27-d135-4ef3-8c28-9941f2104f1c

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Theorems.hex_cf.hex_a5.Thm_Section4_RealForms_FiniteDetermination_cuspCoordinates_mem_coefficientHalfspace_iff
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_f8.hex_8d.Thm_Section4_RealForms_EisensteinDecomposition_coordinates_to_cuspPart
import Theorems.hex_14.hex_74.Thm_Section4_RealForms_EisensteinDecomposition_cuspPart_toRealModularForm
import Theorems.hex_a6.hex_1b.Thm_Section4_RealForms_NormalizedRealModularForm_coeff_zero
import Theorems.hex_17.hex_00.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffContinuous_apply
import Theorems.hex_c8.hex_b5.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffLinear_apply
import Theorems.hex_26.hex_13.Thm_Section4_RealForms_RealCuspForm_Coordinates_ofForm_toForm
import Theorems.hex_7f.hex_74.Thm_Section4_RealForms_RealCuspForm_Coordinates_toForm_ofForm
import Theorems.hex_61.hex_eb.Thm_Section4_RealForms_RealCuspForm_coe_toRealModularForm
import Theorems.hex_bb.hex_31.Thm_Section4_RealForms_RealCuspForm_coeff_toRealModularForm
import Theorems.hex_9b.hex_59.Thm_Section4_RealForms_RealCuspForm_coeff_zero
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
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination
namespace Section4.RealForms.FiniteDetermination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) :
    EisensteinDecomposition.cuspCoordinates k hkpos hk4 f ∈
        nonnegativeCoordinates k hkpos hk4 ↔
      ∀ n, 0 ≤ NormalizedRealModularForm.coeff f n := by
  simp only [mem_nonnegativeCoordinates,
    cuspCoordinates_mem_coefficientHalfspace_iff]
end Section4.RealForms.FiniteDetermination
