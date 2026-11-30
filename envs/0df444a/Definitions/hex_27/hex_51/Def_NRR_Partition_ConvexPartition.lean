-- Prove2me | Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
-- name    : NRR_Partition_ConvexPartition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:56:02.296546+00:00
-- url     : https://prove2.me/theorems/275172d3-351d-52bc-be5b-7993736afb75
-- title:
--   Convex Partition
-- statement:
--   Definitions and structural lemmas for Convex Partition, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Partition/ConvexPartition.lean

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
set_option autoImplicit true
open MeasureTheory
namespace NRR
structure ConvexPartition (K : Body) (n : ℕ) where
  /-- The `i`‑th convex piece. -/
  piece : Fin n → Body
  /-- Each piece is contained in `K`. -/
  subset : ∀ i, (piece i : Set E2) ⊆ (K : Set E2)
  /-- The pieces cover `K`. -/
  covers : (K : Set E2) ⊆ ⋃ i, (piece i : Set E2)
  /-- Distinct pieces overlap only on a null set. -/
  nullOverlap : ∀ i j, i ≠ j → volume ((piece i : Set E2) ∩ (piece j : Set E2)) = 0
namespace ConvexPartition
def IsEqualArea {K : Body} {n : ℕ} (P : ConvexPartition K n) : Prop :=
  ∀ i j, (P.piece i).area = (P.piece j).area
end ConvexPartition
end NRR


