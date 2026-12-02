-- Prove2me | solution 1 for SquareMaximality.Boundary.slidingWindowInjection_encodedBoundaryVacancies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:19:41.782507+00:00
-- url     : https://prove2.me/submissions/8cbe9126-a381-4f6a-899d-e75793691f73

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Theorems.hex_b6.hex_a7.Thm_SquareMaximality_Boundary_boundaryRootedComponents_encodedBoundaryVacancies
import Theorems.hex_3a.hex_9a.Thm_SquareMaximality_Boundary_slidingWindowInjection_of_components


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S p : ℕ) (A : Finset Point) :
    SlidingWindowInjection R S p
      (boundaryVacancies R S (encodedVacancies R S A)) :=
  slidingWindowInjection_of_components
    (boundaryRootedComponents_encodedBoundaryVacancies R S A)
end SquareMaximality.Boundary
