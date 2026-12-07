-- Prove2me | solution 2 for VectorSublattice.mem_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:29.725483+00:00
-- url     : https://prove2.me/submissions/7c148a92-78ce-4795-93a8-7088649bbd6e

module
public import Definitions.hex_53.hex_6b.Def_LeanPool_OrderClosures_BanLat_Disjoint
public import Definitions.hex_8e.hex_1e.Def_LeanPool_OrderClosures_BanLat_LLexpr
public import Definitions.hex_63.hex_db.Def_LeanPool_OrderClosures_BanLat_Normed
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Order.Sublattice
public import Mathlib.Order.SupClosed
public import Definitions.hex_6d.hex_a5.Def_LeanPool_OrderClosures_BanLat_Substructures_Sublattice
set_option autoImplicit true
@[expose] public section
public section
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [VectorLattice X]
open VectorSublattice
variable (Y : VectorSublattice X)
theorem solution {x : X} : x ∈ (⊥ : VectorSublattice X) ↔ x = 0 := by 
  first | exact Iff.rfl | rfl | simp | tauto
