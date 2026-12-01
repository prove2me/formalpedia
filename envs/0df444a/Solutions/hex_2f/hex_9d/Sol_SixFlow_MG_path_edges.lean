-- Prove2me | solution 1 for SixFlow.MG.path_edges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:01:22.687876+00:00
-- url     : https://prove2.me/submissions/5f16200d-2e51-440e-8734-548713809e06

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_87.hex_21.Thm_SixFlow_MG_mem_ins
public import Theorems.hex_5e.hex_f4.Thm_SixFlow_MG_shadow_adj
public import Theorems.hex_89.hex_ef.Thm_SixFlow_MG_bd_add
public import Theorems.hex_f4.hex_4b.Thm_SixFlow_MG_bd_zero
public import Theorems.hex_31.hex_5b.Thm_SixFlow_MG_bd_ind_single
public import Theorems.hex_6e.hex_32.Thm_SixFlow_MG_ind_union
public import Theorems.hex_7a.hex_7a.Thm_SixFlow_MG_Ev_union
public import Theorems.hex_73.hex_d3.Thm_SixFlow_MG_Conn_union
public import Theorems.hex_af.hex_c2.Thm_SixFlow_MG_Conn_single
public import Theorems.hex_dc.hex_0b.Thm_SixFlow_MG_Conn_singleton_empty

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
theorem _root_.solution {Q : Finset E} (hQ : Q ⊆ M.act) {a b : V} (p : (M.shadow Q).Walk a b)
    (hp : p.IsPath) : ∃ P W, P ⊆ Q ∧ W ⊆ p.support.toFinset ∧ a ∈ W ∧ b ∈ W ∧ M.Conn P W ∧
      M.bd (ind P (1 : ZMod 2)) = fun v => (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  induction p with
  | nil =>
    refine ⟨∅, {_}, empty_subset _, by simp, mem_singleton_self _, mem_singleton_self _,
      Conn.singleton_empty _, ?_⟩
    rw [show ind (∅ : Finset E) (1 : ZMod 2) = 0 from funext fun e => by simp [ind], bd_zero]
    funext v
    simp only [Pi.zero_apply]
    split_ifs <;> decide
  | @cons a c b hadj p ih =>
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨P, W, hPQ, hW, hcW, hbW, hC, hbd⟩ := ih hp.1
    have hadj' := hadj
    rw [shadow_adj] at hadj
    obtain ⟨⟨e, he, he'⟩, hne⟩ := hadj
    have heA := hQ he
    have hends : (M.src e = a ∧ M.tgt e = c) ∨ (M.src e = c ∧ M.tgt e = a) := by
      rcases Sym2.eq_iff.mp he' with h | h
      · exact Or.inl h
      · exact Or.inr h
    have haW : a ∉ W := fun h => hp.2 (by simpa using hW h)
    have heP : e ∉ P := by
      intro h
      have := mem_ins.mp (hC.1 h)
      rcases hends with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact haW (h1 ▸ this.2.1)
      · exact haW (h2 ▸ this.2.2)
    refine ⟨insert e P, insert a W, insert_subset he hPQ, ?_, mem_insert_self _ _,
      mem_insert_of_mem hbW, ?_, ?_⟩
    · intro v hv
      rw [mem_insert] at hv
      rcases hv with rfl | hv
      · simp
      · have := hW hv
        simp only [List.mem_toFinset, Walk.support_cons, List.mem_cons] at this ⊢
        exact Or.inr this
    · have hC1 : M.Conn {e} {M.src e, M.tgt e} := Conn.single heA
      have hcE : c ∈ ({M.src e, M.tgt e} : Finset V) := by
        rcases hends with ⟨-, h⟩ | ⟨h, -⟩ <;> simp [h]
      have := hC1.union hC hcE hcW
      have hpair : ({M.src e, M.tgt e} : Finset V) = {a, c} := by
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        exact pair_comm c a
      have hset : ({M.src e, M.tgt e} : Finset V) ∪ W = insert a W := by
        rw [hpair]
        ext v
        simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ((rfl | rfl) | h)
          exacts [Or.inl rfl, Or.inr hcW, Or.inr h]
        · rintro (rfl | h)
          exacts [Or.inl (Or.inl rfl), Or.inr h]
      rw [← hset, insert_eq]
      exact this
    · rw [insert_eq, ind_union (disjoint_singleton_left.mpr heP), bd_add, hbd]
      funext v
      rw [Pi.add_apply, bd_ind_single heA]
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
        by_cases hva : v = a <;> by_cases hvc : v = c <;> by_cases hvb : v = b <;>
        simp_all [eq_comm] <;> decide
end SixFlow.MG
