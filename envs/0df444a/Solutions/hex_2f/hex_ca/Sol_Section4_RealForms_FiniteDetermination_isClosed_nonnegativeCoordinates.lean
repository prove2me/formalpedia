-- Prove2me | solution 1 for Section4.RealForms.FiniteDetermination.isClosed_nonnegativeCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:56:19.620671+00:00
-- url     : https://prove2.me/submissions/a4ac6989-c03b-4523-a185-cc0110fd2b3f

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Theorems.hex_18.hex_20.Thm_Section4_FiniteHalfspace_isClosed_fullIntersection


set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination
namespace Section4.RealForms.FiniteDetermination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    IsClosed (nonnegativeCoordinates k hkpos hk4) := by
  exact FiniteHalfspace.isClosed_fullIntersection
    (EisensteinDecomposition.eisensteinCoeff k hkpos hk4)
    (RealCuspForm.Coordinates.coeffContinuous (k := (k : ℤ)))
end Section4.RealForms.FiniteDetermination
