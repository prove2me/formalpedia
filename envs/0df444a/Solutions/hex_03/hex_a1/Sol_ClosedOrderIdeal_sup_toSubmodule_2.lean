-- Prove2me | solution 2 for ClosedOrderIdeal.sup_toSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:27.827678+00:00
-- url     : https://prove2.me/submissions/b90ae0f2-5ca8-4a0a-afa3-28bb062b7e5c

module
public import Definitions.hex_6d.hex_a5.Def_LeanPool_OrderClosures_BanLat_Substructures_Sublattice
public import Definitions.hex_63.hex_db.Def_LeanPool_OrderClosures_BanLat_Normed
public import Definitions.hex_a6.hex_9f.Def_LeanPool_OrderClosures_BanLat_OrderUnit
public import Mathlib.Analysis.Normed.Group.Completeness
public import Definitions.hex_45.hex_70.Def_LeanPool_OrderClosures_BanLat_Substructures_Ideal
set_option autoImplicit true
@[expose] public section
public section
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [VectorLattice X]
open ClosedOrderIdeal
variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [BanachLattice X]
theorem solution (J₁ J₂ : ClosedOrderIdeal X) :
    (J₁ ⊔ J₂).toSubmodule = J₁.toSubmodule + J₂.toSubmodule := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toSubmodule; first | rfl | ring | abel | norm_num | simp_all | grind)
