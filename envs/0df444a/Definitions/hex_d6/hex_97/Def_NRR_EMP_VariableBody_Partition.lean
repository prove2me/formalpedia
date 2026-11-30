-- Prove2me | Definitions.hex_d6.hex_97.Def_NRR_EMP_VariableBody_Partition
-- name    : NRR_EMP_VariableBody_Partition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:47:12.789915+00:00
-- url     : https://prove2.me/theorems/d69789f5-2a15-540b-99dd-2a77c6bf3f83
-- title:
--   Partition
-- statement:
--   Definitions and structural lemmas for Partition, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Partition.lean

import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
import Theorems.hex_3a.hex_d9.Thm_NRR_EMP_powerPartition_covers
import Theorems.hex_89.hex_ba.Thm_NRR_EMP_powerPartition_isEqualArea
import Theorems.hex_2b.hex_66.Thm_NRR_EMP_powerPartition_nullOverlap
import Theorems.hex_f7.hex_59.Thm_NRR_SolidConvexBody_area_pos

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
namespace NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
omit [CompactSpace X]
noncomputable def partition
    (z : BodySpace K A × X) :
    ConvexPartition (solidBody hA z.1) n :=
  EMP.powerPartition (solidBody hA z.1) (sites z.2) hn
    (BodySpace.area_pos hA z.1)
theorem partition_isEqualArea
    (z : BodySpace K A × X) :
    (partition sites hA hn z).IsEqualArea :=
  EMP.powerPartition_isEqualArea (solidBody hA z.1) (sites z.2) hn
    (BodySpace.area_pos hA z.1)
theorem partition_covers
    (z : BodySpace K A × X) :
    (solidBody hA z.1 : Set Plane) ⊆
      ⋃ i, ((partition sites hA hn z).piece i : Set Plane) :=
  EMP.powerPartition_covers (solidBody hA z.1) (sites z.2) hn
    (BodySpace.area_pos hA z.1)
theorem partition_nullOverlap
    (z : BodySpace K A × X)
    (i j : Fin n) (hij : i ≠ j) :
    volume (((partition sites hA hn z).piece i : Set Plane) ∩
      ((partition sites hA hn z).piece j : Set Plane)) = 0 :=
  EMP.powerPartition_nullOverlap (solidBody hA z.1) (sites z.2) hn
    (BodySpace.area_pos hA z.1) i j hij
variable (z : BodySpace K A × X)
theorem partition_piece_carrier_eq_child
    (i : Fin n) :
    ((partition sites hA hn z).piece i : Set Plane) =
      ((child sites hA hn z i).body : Set Plane) :=
  rfl
structure Witness
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (z : BodySpace K A × X) where
  /-- The canonical equal-area power partition of the variable solid body. -/
  partition : ConvexPartition (solidBody hA z.1) n
  /-- The continuously varying child bodies, one per piece. -/
  child : Fin n → BodySpace K (A / (n : ℝ))
  /-- Each piece agrees, as a set, with the corresponding child body. -/
  piece_eq :
    ∀ i, (partition.piece i : Set Plane) = ((child i).body : Set Plane)
  /-- All pieces have equal area. -/
  equalArea : partition.IsEqualArea
  /-- The pieces cover the variable solid body. -/
  covers :
    ((solidBody hA z.1 : Geometry.ConvexBody Plane) : Set Plane) ⊆
      ⋃ i, (partition.piece i : Set Plane)
  /-- Distinct pieces overlap only on a null set. -/
  nullOverlap :
    ∀ i j, i ≠ j →
      volume ((partition.piece i : Set Plane) ∩
        (partition.piece j : Set Plane)) = 0
noncomputable def witness
    (z : BodySpace K A × X) :
    Witness sites hA hn z where
  partition := partition sites hA hn z
  child i := child sites hA hn z i
  piece_eq i := partition_piece_carrier_eq_child sites hA hn z i
  equalArea := partition_isEqualArea sites hA hn z
  covers := partition_covers sites hA hn z
  nullOverlap i j hij := partition_nullOverlap sites hA hn z i j hij
end NRR.EMP.VariableBody


