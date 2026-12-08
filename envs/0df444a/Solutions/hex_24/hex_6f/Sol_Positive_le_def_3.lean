-- Prove2me | solution 3 for Positive.le_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:13:13.90415+00:00
-- url     : https://prove2.me/submissions/459a87f2-a588-4f26-831d-343746589922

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Positive; first | rfl | simp_all | ring | omega | grind | aesop)
