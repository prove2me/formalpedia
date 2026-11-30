-- Prove2me | solution 1 for PaperI.Split.ofEquiv.exists_triMap_mixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:58:48.544874+00:00
-- url     : https://prove2.me/submissions/3d7fefb3-f455-4565-ae65-c8601350dbb5

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {p m : ℕ} (E : Fin p ⊕ Fin m ≃ V)
variable {G E}
variable (hcl : ∀ i j : Fin p, i ≠ j → G.Adj (E (Sum.inl i)) (E (Sum.inl j)))
variable (hind : ∀ a b : Fin m, ¬ G.Adj (E (Sum.inr a)) (E (Sum.inr b)))
open PaperI.Split PaperI.Split.ofEquiv
omit [Fintype V]
namespace PaperI.Split.ofEquiv
theorem _root_.solution {v : Fin m} {x y : Fin p} (hxy : x ≠ y)
    (hx : G.Adj (E (Sum.inr v)) (E (Sum.inl x))) (hy : G.Adj (E (Sum.inr v)) (E (Sum.inl y))) :
    ∃ T, triMap G E T = {E (Sum.inr v), E (Sum.inl x), E (Sum.inl y)} := by
  have hx' : x ∈ (Split.ofEquiv G E).N v := mem_filter.mpr ⟨mem_univ _, hx⟩
  have hy' : y ∈ (Split.ofEquiv G E).N v := mem_filter.mpr ⟨mem_univ _, hy⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨Sum.inr ⟨(v, x, y), h, hx', hy'⟩, rfl⟩
  · exact ⟨Sum.inr ⟨(v, y, x), h, hy', hx'⟩, by
      ext; simp only [triMap, mem_insert, mem_singleton]; tauto⟩
end PaperI.Split.ofEquiv
