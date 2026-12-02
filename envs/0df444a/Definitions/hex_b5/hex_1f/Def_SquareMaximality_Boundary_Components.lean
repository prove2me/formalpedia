-- Prove2me | Definitions.hex_b5.hex_1f.Def_SquareMaximality_Boundary_Components
-- name    : SquareMaximality_Boundary_Components
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:23:25.54214+00:00
-- url     : https://prove2.me/theorems/b51f14ca-3f51-5c72-9161-2386c0c87c7c
-- title:
--   Components
-- statement:
--   Definitions and structural lemmas for Components, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Components.lean

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Theorems.hex_7a.hex_24.Thm_SquareMaximality_Boundary_interiorVacancies_subset

set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open SimpleGraph
noncomputable def interiorComponentClasses (R S : ℕ) (V : Finset LatticePoint) :
    Finset (kingGraph V).ConnectedComponent := by
  classical
  exact (interiorVacancies R S V).attach.image fun p =>
    (kingGraph V).connectedComponentMk
      ⟨p.1, interiorVacancies_subset R S V p.2⟩
abbrev InteriorComponentIndex (R S : ℕ) (V : Finset LatticePoint) :=
  {c : (kingGraph V).ConnectedComponent // c ∈ interiorComponentClasses R S V}
noncomputable def interiorComponent (R S : ℕ) (V : Finset LatticePoint)
    (c : InteriorComponentIndex R S V) : Finset LatticePoint := by
  classical
  exact (Finset.univ.filter fun p : {z // z ∈ V} =>
    (kingGraph V).connectedComponentMk p = c.1).image Subtype.val
noncomputable def allInteriorComponents (R S : ℕ) (V : Finset LatticePoint) :
    Finset LatticePoint := by
  classical
  exact Finset.univ.biUnion (interiorComponent R S V)
end Boundary
end SquareMaximality


