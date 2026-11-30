-- Prove2me | solution 1 for Section4.RealForms.EisensteinDecomposition.eq_eisenstein_add_cuspPart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:50:55.000816+00:00
-- url     : https://prove2.me/submissions/047d1b4d-3a04-4d6e-9ee8-139ddbad00ad

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Theorems.hex_14.hex_74.Thm_Section4_RealForms_EisensteinDecomposition_cuspPart_toRealModularForm
import Theorems.hex_a6.hex_1b.Thm_Section4_RealForms_NormalizedRealModularForm_coeff_zero
import Theorems.hex_17.hex_00.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffContinuous_apply
import Theorems.hex_c8.hex_b5.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffLinear_apply
import Theorems.hex_26.hex_13.Thm_Section4_RealForms_RealCuspForm_Coordinates_ofForm_toForm
import Theorems.hex_7f.hex_74.Thm_Section4_RealForms_RealCuspForm_Coordinates_toForm_ofForm
import Theorems.hex_61.hex_eb.Thm_Section4_RealForms_RealCuspForm_coe_toRealModularForm
import Theorems.hex_bb.hex_31.Thm_Section4_RealForms_RealCuspForm_coeff_toRealModularForm
import Theorems.hex_9b.hex_59.Thm_Section4_RealForms_RealCuspForm_coeff_zero
attribute [local simp] Section4.RealForms.NormalizedRealModularForm.coeff_zero
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffContinuous_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffLinear_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.ofForm_toForm
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.toForm_ofForm
attribute [local simp] Section4.RealForms.RealCuspForm.coe_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_zero


attribute [local simp] Section4.RealForms.EisensteinDecomposition.cuspPart_toRealModularForm

set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDecomposition
namespace Section4.RealForms.EisensteinDecomposition
theorem _root_.solution (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (f : NormalizedRealModularForm (k : ℤ)) :
    f.1 = eisenstein k hkpos hk4 +
      RealCuspForm.toRealModularForm (cuspPart k hkpos hk4 f) := by
  rw [cuspPart_toRealModularForm]
  simp [cuspDifference]
end Section4.RealForms.EisensteinDecomposition
