-- Prove2me | solution 1 for Section4.RealForms.EisensteinDecomposition.coeff_eq_eisenstein_add_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:49.108814+00:00
-- url     : https://prove2.me/submissions/27a4ac09-e2c3-4527-b544-2d4325f42f9c

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Theorems.hex_ab.hex_b4.Thm_Section4_RealForms_EisensteinDecomposition_eq_eisenstein_add_coordinates

set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDecomposition
namespace Section4.RealForms.EisensteinDecomposition
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) (n : ℕ) :
    NormalizedRealModularForm.coeff f n = eisensteinCoeff k hkpos hk4 n +
      RealCuspForm.Coordinates.coeffContinuous n (cuspCoordinates k hkpos hk4 f) := by
  calc
    NormalizedRealModularForm.coeff f n = RealModularForm.coeff f.1 n := rfl
    _ = RealModularForm.coeff
        (eisenstein k hkpos hk4 + RealCuspForm.toRealModularForm
          (RealCuspForm.Coordinates.toForm (k : ℤ) (cuspCoordinates k hkpos hk4 f))) n :=
      congrArg (fun F : RealModularForm (k : ℤ) ↦ RealModularForm.coeff F n)
        (eq_eisenstein_add_coordinates k hkpos hk4 f)
    _ = RealModularForm.coeff (eisenstein k hkpos hk4) n +
        RealCuspForm.coeff
          (RealCuspForm.Coordinates.toForm (k : ℤ) (cuspCoordinates k hkpos hk4 f)) n := by
      change RealModularForm.coeffLinear n
          (eisenstein k hkpos hk4 + RealCuspForm.toRealModularForm
            (RealCuspForm.Coordinates.toForm (k : ℤ) (cuspCoordinates k hkpos hk4 f))) = _
      rw [map_add]
      rfl
    _ = eisensteinCoeff k hkpos hk4 n +
        RealCuspForm.Coordinates.coeffContinuous n (cuspCoordinates k hkpos hk4 f) := by
      rfl
end Section4.RealForms.EisensteinDecomposition
