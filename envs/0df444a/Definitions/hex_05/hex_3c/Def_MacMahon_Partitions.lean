-- Prove2me | Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
-- name    : MacMahon_Partitions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T21:27:05.021858+00:00
-- url     : https://prove2.me/theorems/053c20ea-5fec-5b09-9ab6-ceae2e97cabe
-- title:
--   Partitions
-- statement:
--   Definitions and structural lemmas for Partitions, from Jason Davies (jasondavies/macmahon-min-universal-sets; see pinned Apache-2.0 LICENSE and source headers)'s pinned The ten minimum universal sets of MacMahon cubes development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def triple : Fin 10 → Finset Label :=
  ![{0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,2,3},
    {0,2,4}, {0,2,5}, {0,3,4}, {0,3,5}, {0,4,5}]
def twoTriangles (s : Finset Label) : Inventory := fun p =>
  if p.1 ≠ p.2 ∧ ((p.1 ∈ s ∧ p.2 ∈ s) ∨ (p.1 ∉ s ∧ p.2 ∉ s)) then 1 else 0
def winner (b : Fin 10) : Inventory := twoTriangles (triple b)
end MacMahon


