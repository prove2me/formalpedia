-- Prove2me | Definitions.hex_75.hex_66.Def_MarshallHall_Separation
-- name    : MarshallHall_Separation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T07:54:45.99254+00:00
-- url     : https://prove2.me/theorems/7566068d-0fa4-562a-978f-349dbc486d77
-- title:
--   Separation
-- statement:
--   Definitions and structural lemmas for Separation, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Separation.lean

import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Mathlib.GroupTheory.Finiteness
set_option autoImplicit true
open Set Function
noncomputable section
namespace MarshallHall
universe u
variable {α : Type u}
def coreStateSet [DecidableEq α] (H : Subgroup (FreeGroup α))
    (S : Finset (FreeGroup α)) (g : FreeGroup α) :
    Set (LeftCosetQuotient H) :=
  (fun x : FreeGroup α => (Quotient.mk'' x : LeftCosetQuotient H)) ''
    (corePoints S g : Set (FreeGroup α))
end MarshallHall


