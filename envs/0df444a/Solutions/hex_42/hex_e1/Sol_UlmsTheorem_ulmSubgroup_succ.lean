-- Prove2me | solution 1 for UlmsTheorem.ulmSubgroup_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:54:20.206577+00:00
-- url     : https://prove2.me/submissions/00c85bdf-952e-4a03-a92b-38cf00a0d648

module
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Definitions.hex_f6.hex_fb.Def_LeanPool_UlmsTheorem_PGroups_Subgroups
public import Mathlib.Algebra.Module.NatInt
public import Definitions.hex_e5.hex_0a.Def_LeanPool_UlmsTheorem_PGroups_UlmSubgroups
public import Theorems.hex_45.hex_65.Thm_UlmsTheorem_ulmSubgroup_zero
public import Theorems.hex_a8.hex_93.Thm_UlmsTheorem_ulmSubgroup_add_one
public import Theorems.hex_f8.hex_67.Thm_UlmsTheorem_mem_pImage
attribute [local simp] UlmsTheorem.mem_pImage


attribute [local simp] UlmsTheorem.ulmSubgroup_zero

set_option autoImplicit true
@[expose] public section
public section
open UlmsTheorem
open Ordinal
variable (p : ℕ)
variable {G : Type*} [AddCommGroup G]
namespace UlmsTheorem
theorem _root_.solution (α : Ordinal) :
    ulmSubgroup p (Order.succ α) (G := G) = pImage p (ulmSubgroup p α) := by
  simpa using ulmSubgroup_add_one p (G := G) α
end UlmsTheorem
