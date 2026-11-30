-- Prove2me | solution 1 for Erdos274.injOn_mk_smul_coset_of_inf_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:08.618313+00:00
-- url     : https://prove2.me/submissions/36c43919-a19e-43dd-b221-0d03f5210a18

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]
namespace Erdos274
theorem _root_.solution {P Q : Subgroup G} (hPQ : P ⊓ Q = ⊥)
    (z : G) :
    Set.InjOn (QuotientGroup.mk : G → G ⧸ P) (z • (Q : Set G)) := by
  rintro u hu v hv huv
  obtain ⟨qu, hqu, rfl⟩ := hu
  obtain ⟨qv, hqv, rfl⟩ := hv
  have h1 : (z * qu)⁻¹ * (z * qv) ∈ P := (QuotientGroup.eq).mp huv
  have h2 : (z * qu)⁻¹ * (z * qv) ∈ Q := by
    have : (z * qu)⁻¹ * (z * qv) = qu⁻¹ * qv := by group
    rw [this]
    exact Q.mul_mem (Q.inv_mem hqu) hqv
  have h3 : (z * qu)⁻¹ * (z * qv) = 1 := by
    have := hPQ ▸ Subgroup.mem_inf.mpr ⟨h1, h2⟩
    simpa using this
  have h4 : qu = qv := by
    have h5 : (z * qu)⁻¹ * (z * qv) = qu⁻¹ * qv := by group
    rw [h5] at h3
    exact inv_mul_eq_one.mp h3
  simp [h4]
end Erdos274
