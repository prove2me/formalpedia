-- Prove2me | Definitions.hex_48.hex_28.Def_MacMahon_Types
-- name    : MacMahon_Types
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T21:07:42.210128+00:00
-- url     : https://prove2.me/theorems/4828c75d-b930-433a-bd89-a47be9db0e17
-- title:
--   Types
-- statement:
--   Definitions and structural lemmas for Types, from Jason Davies (jasondavies/macmahon-min-universal-sets; see pinned Apache-2.0 LICENSE and source headers)'s pinned The ten minimum universal sets of MacMahon cubes development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Types.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MacMahon
abbrev Label := Fin 6
abbrev Pair := Label × Label
abbrev Corner := Fin 40
abbrev Slot := Fin 8
abbrev Inventory := Pair → ℕ
end MacMahon


