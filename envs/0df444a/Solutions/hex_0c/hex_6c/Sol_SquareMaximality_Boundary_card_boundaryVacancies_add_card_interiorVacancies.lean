-- Prove2me | solution 1 for SquareMaximality.Boundary.card_boundaryVacancies_add_card_interiorVacancies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:26:41.140595+00:00
-- url     : https://prove2.me/submissions/55291eac-59bb-46d0-8e12-632f9bf58a1d

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Theorems.hex_44.hex_28.Thm_SquareMaximality_Boundary_boundaryVacancies_disjoint_interiorVacancies
import Theorems.hex_be.hex_dc.Thm_SquareMaximality_Boundary_boundaryVacancies_union_interiorVacancies

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint) :
    (boundaryVacancies R S V).card + (interiorVacancies R S V).card = V.card := by
  calc
    (boundaryVacancies R S V).card + (interiorVacancies R S V).card =
        (boundaryVacancies R S V ∪ interiorVacancies R S V).card :=
      (Finset.card_union_of_disjoint
        (boundaryVacancies_disjoint_interiorVacancies R S V)).symm
    _ = V.card := congrArg Finset.card
      (boundaryVacancies_union_interiorVacancies R S V)
end SquareMaximality.Boundary
