-- Prove2me | Definitions.hex_84.hex_28.Def_NRR_PrimePolyhedron_FoxNeuwirth_Phase5Complete
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_Phase5Complete
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:20:52.186376+00:00
-- url     : https://prove2.me/theorems/842896bf-b673-5296-bffd-9cfe06affbc8
-- title:
--   Phase5 Complete
-- statement:
--   Definitions and structural lemmas for Phase5 Complete, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Phase5Complete.lean

import Definitions.hex_50.hex_6e.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellAtlas
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
set_option autoImplicit true
namespace NRR
variable {p : ℕ}
structure FoxNeuwirthPhase5Data (hp : Nat.Prime p) where
  model : PrimeConfigurationModel hp
  topCell : Type
  [topCellFintype : Fintype topCell]
  [topCellDecidableEq : DecidableEq topCell]
  cellDimension : topCell → ℕ
  top_dimension : ∀ c, cellDimension c = p - 1
  hasConcreteModel : model = foxNeuwirthTopCellModel hp
attribute [instance]
  FoxNeuwirthPhase5Data.topCellFintype
  FoxNeuwirthPhase5Data.topCellDecidableEq
noncomputable def foxNeuwirthPhase5Data
    (hp : Nat.Prime p) : FoxNeuwirthPhase5Data hp where
  model := foxNeuwirthTopCellModel hp
  topCell := FoxNeuwirthTopCell p
  cellDimension := fun _ => p - 1
  top_dimension := fun _ => rfl
  hasConcreteModel := rfl
end NRR


