-- Prove2me | solution 2 for Positive.le_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:21.603479+00:00
-- url     : https://prove2.me/submissions/5f7f25de-6558-4e35-8bba-8af4c3350f90

module
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Definitions.hex_63.hex_db.Def_LeanPool_OrderClosures_BanLat_Normed
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.Algebra.Module.Equiv
public import Definitions.hex_12.hex_51.Def_LeanPool_OrderClosures_BanLat_Operators_Positive
set_option autoImplicit true
@[expose] public section
public section
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Lattice X] [Lattice Y]
  [IsOrderedAddMonoid X] [IsOrderedAddMonoid Y] [VectorLattice X] [VectorLattice Y]
open Positive
theorem solution {T S : X →ₗ[ℝ] Y} : T ≤ S ↔ Positive (S - T) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
