-- Prove2me | solution 1 for Section4.RealForms.EisensteinDecomposition.existsUnique_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:57:02.196176+00:00
-- url     : https://prove2.me/submissions/200705e9-508d-4239-9fc2-c07cd59a70b6

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Theorems.hex_ab.hex_b4.Thm_Section4_RealForms_EisensteinDecomposition_eq_eisenstein_add_coordinates
import Theorems.hex_0d.hex_6c.Thm_Section4_RealForms_RealCuspForm_toRealModularForm_injective


set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDecomposition
namespace Section4.RealForms.EisensteinDecomposition
theorem _root_.solution (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (f : NormalizedRealModularForm (k : ℤ)) :
    ∃! v : RealCuspForm.Coordinates.Space (k : ℤ),
      f.1 = eisenstein k hkpos hk4 + RealCuspForm.toRealModularForm
        (RealCuspForm.Coordinates.toForm (k : ℤ) v) := by
  refine ⟨cuspCoordinates k hkpos hk4 f,
    eq_eisenstein_add_coordinates k hkpos hk4 f, ?_⟩
  intro v hv
  apply (RealCuspForm.Coordinates.toForm (k : ℤ)).injective
  apply RealCuspForm.toRealModularForm_injective
  apply add_left_cancel (a := eisenstein k hkpos hk4)
  exact hv.symm.trans (eq_eisenstein_add_coordinates k hkpos hk4 f)
end Section4.RealForms.EisensteinDecomposition
