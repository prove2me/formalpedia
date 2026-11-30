-- Prove2me | Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
-- name    : MacMahon_Classification
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T21:33:18.580894+00:00
-- url     : https://prove2.me/theorems/4a3cc0f8-f3f7-5004-bbf2-4eda8a6d3eb4
-- title:
--   Classification
-- statement:
--   Definitions and structural lemmas for Classification, from Jason Davies (jasondavies/macmahon-min-universal-sets; see pinned Apache-2.0 LICENSE and source headers)'s pinned The ten minimum universal sets of MacMahon cubes development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Classification.lean

module
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MacMahon
open scoped BigOperators
def relabel (e : Equiv.Perm Label) (a : Inventory) : Inventory :=
  fun p => a (e p.1, e p.2)
end MacMahon


