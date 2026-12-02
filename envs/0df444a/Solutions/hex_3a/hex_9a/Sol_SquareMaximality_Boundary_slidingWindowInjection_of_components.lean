-- Prove2me | solution 1 for SquareMaximality.Boundary.slidingWindowInjection_of_components
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:13.696948+00:00
-- url     : https://prove2.me/submissions/6b934ca6-026c-4b38-99bd-bc55e3190361

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Theorems.hex_7b.hex_32.Thm_SquareMaximality_Boundary_slidingWindowInjection_of_rootedForest

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution {R S p : ℕ} {V : Finset LatticePoint}
    (hcomp : BoundaryRootedComponents R S V) :
    SlidingWindowInjection R S p V :=
  slidingWindowInjection_of_rootedForest (rootedRunForestOfComponents hcomp)
end SquareMaximality.Boundary
