-- Prove2me | Definitions.hex_dc.hex_b7.Def_MarshallHall_Hall
-- name    : MarshallHall_Hall
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:10:14.673252+00:00
-- url     : https://prove2.me/theorems/dcb7d267-15bb-5bf1-8bec-2d71227ea139
-- title:
--   Hall
-- statement:
--   Definitions and structural lemmas for Hall, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Hall.lean

import Definitions.hex_c9.hex_60.Def_MarshallHall_Completion
import Definitions.hex_75.hex_66.Def_MarshallHall_Separation
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
namespace MarshallHall
universe u
variable {α : Type u} [DecidableEq α]
end MarshallHall


