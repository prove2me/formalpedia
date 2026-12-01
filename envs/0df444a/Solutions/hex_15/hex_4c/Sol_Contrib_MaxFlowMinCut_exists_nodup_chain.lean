-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.exists_nodup_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:22:51.877746+00:00
-- url     : https://prove2.me/submissions/d22850e4-287e-41c2-bfbb-ff06f210cffd

module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
section
@[expose] public section
namespace Contrib.MaxFlowMinCut
section NodupChain
open List
private theorem dup_decomp {α : Type*} {x : α} {l : List α}
    (h : List.Duplicate x l) : ∃ A B C, l = A ++ x :: (B ++ x :: C) := by
  induction h with
  | @cons_mem l hx =>
      obtain ⟨B, C, rfl⟩ := List.append_of_mem hx
      exact ⟨[], B, C, rfl⟩
  | @cons_duplicate y l hd ih =>
      obtain ⟨A, B, C, rfl⟩ := ih
      exact ⟨y :: A, B, C, rfl⟩
private theorem chain_splice {α : Type*} {R : α → α → Prop} {x : α} {A B C : List α}
    (h : List.IsChain R (A ++ x :: (B ++ x :: C))) : List.IsChain R (A ++ x :: C) := by
  rw [isChain_split] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [← cons_append, isChain_split] at h2
  exact h2.2
private theorem nodup_chain_core {α : Type*} {R : α → α → Prop} :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → l ≠ [] → l.IsChain R →
      ∃ l', l' ≠ [] ∧ l'.IsChain R ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast? ∧ l'.Nodup := by
  intro n
  induction n with
  | zero =>
      intro l hlen hne _
      exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)) hne
  | succ n ih =>
      intro l hlen hne hchain
      by_cases hnd : l.Nodup
      · exact ⟨l, hne, hchain, rfl, rfl, hnd⟩
      · obtain ⟨x, hx⟩ := (exists_duplicate_iff_not_nodup).mpr hnd
        obtain ⟨A, B, C, rfl⟩ := dup_decomp hx
        -- The spliced list `A ++ x :: C`.
        have hchain' : List.IsChain R (A ++ x :: C) := chain_splice hchain
        have hne' : (A ++ x :: C) ≠ [] := by cases A <;> simp
        -- head? is preserved.
        have hhead : (A ++ x :: C).head? = (A ++ x :: (B ++ x :: C)).head? := by
          cases A <;> rfl
        -- getLast? is preserved: both equal `getLast? (x :: C)`.
        have hlast : (A ++ x :: C).getLast? = (A ++ x :: (B ++ x :: C)).getLast? := by
          have e1 : (A ++ x :: C).getLast? = (x :: C).getLast? := getLast?_append_cons A x C
          have e2 : (A ++ x :: (B ++ x :: C)).getLast? = (x :: C).getLast? := by
            rw [getLast?_append_cons]
            rw [show (x :: (B ++ x :: C)) = (x :: B) ++ x :: C from by rw [cons_append]]
            rw [getLast?_append_cons]
          rw [e1, e2]
        -- length strictly decreased, so ≤ n.
        have hlen' : (A ++ x :: C).length ≤ n := by
          simp only [List.length_append, List.length_cons] at hlen ⊢
          omega
        obtain ⟨l', hl'ne, hl'chain, hl'head, hl'last, hl'nodup⟩ := ih _ hlen' hne' hchain'
        exact ⟨l', hl'ne, hl'chain, hl'head.trans hhead, hl'last.trans hlast, hl'nodup⟩
end NodupChain
section PathBalance
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
end PathBalance
section Network
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
end Network
end Contrib.MaxFlowMinCut
end
end

set_option autoImplicit true
@[expose] public section
public section
open Contrib Contrib.MaxFlowMinCut
open List
namespace Contrib.MaxFlowMinCut
theorem _root_.solution {α : Type*} {R : α → α → Prop} {s t : α}
    (h : Relation.ReflTransGen R s t) (_hst : s ≠ t) :
    ∃ l : List α, l.IsChain R ∧ l.head? = some s ∧ l.getLast? = some t ∧ l.Nodup := by
  obtain ⟨l, hlne, hlchain, hlhead, hllast⟩ :=
    List.exists_isChain_ne_nil_of_relationReflTransGen h
  obtain ⟨l', _, hl'chain, hl'head, hl'last, hl'nodup⟩ :=
    nodup_chain_core l.length l le_rfl hlne hlchain
  refine ⟨l', hl'chain, ?_, ?_, hl'nodup⟩
  · rw [hl'head, List.head?_eq_some_head hlne, hlhead]
  · rw [hl'last, List.getLast?_eq_some_getLast hlne, hllast]
end Contrib.MaxFlowMinCut
