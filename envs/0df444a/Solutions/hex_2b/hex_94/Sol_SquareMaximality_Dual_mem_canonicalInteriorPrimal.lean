-- Prove2me | solution 1 for SquareMaximality.Dual.mem_canonicalInteriorPrimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:29:25.863505+00:00
-- url     : https://prove2.me/submissions/de724889-5044-43b3-b1af-1bf59a7f181f

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Theorems.hex_cd.hex_ec.Thm_SquareMaximality_Dual_mem_toPrimalVertices
attribute [local simp] SquareMaximality.Dual.mem_toPrimalVertices



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {R S : ℕ} {A : Finset Point}
    {i : Fin (Boundary.canonicalInteriorCount R S A)}
    {p : Fin (R + 1) × Fin (S + 1)} :
    p ∈ canonicalInteriorPrimal R S A i ↔
      finPoint p ∈ Boundary.interiorComponent R S
        (Boundary.canonicalVacancies R S A)
        ((Boundary.canonicalInteriorEquiv R S A).symm i) :=
  mem_toPrimalVertices (canonicalInterior_subset_grid R S A i)
end SquareMaximality.Dual
