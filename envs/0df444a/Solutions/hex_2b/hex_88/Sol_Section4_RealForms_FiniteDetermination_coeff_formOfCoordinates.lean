-- Prove2me | solution 1 for Section4.RealForms.FiniteDetermination.coeff_formOfCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:56:13.919045+00:00
-- url     : https://prove2.me/submissions/d6c1f2ed-2257-4ca3-a25d-609263cdaec3

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination

set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination
namespace Section4.RealForms.FiniteDetermination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (v : RealCuspForm.Coordinates.Space (k : ℤ)) (n : ℕ) :
    NormalizedRealModularForm.coeff (formOfCoordinates k hkpos hk4 v) n =
      EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n +
        RealCuspForm.Coordinates.coeffContinuous n v := by
  change RealModularForm.coeffLinear n
    (EisensteinDecomposition.eisenstein k hkpos hk4 +
      RealCuspForm.toRealModularForm (RealCuspForm.Coordinates.toForm (k : ℤ) v)) = _
  rw [map_add]
  rfl
end Section4.RealForms.FiniteDetermination
