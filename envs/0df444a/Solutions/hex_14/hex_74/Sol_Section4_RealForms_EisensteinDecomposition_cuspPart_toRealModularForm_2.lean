-- Prove2me | solution 2 for Section4.RealForms.EisensteinDecomposition.cuspPart_toRealModularForm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:33:34.039379+00:00
-- url     : https://prove2.me/submissions/c31ee9a8-ba0f-4d19-8229-d2f833ab4474

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDecomposition
theorem solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) :
    RealCuspForm.toRealModularForm (cuspPart k hkpos hk4 f) =
      cuspDifference k hkpos hk4 f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
