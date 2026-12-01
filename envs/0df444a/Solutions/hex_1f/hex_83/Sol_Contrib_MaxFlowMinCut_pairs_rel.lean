-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.pairs_rel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:08.302152+00:00
-- url     : https://prove2.me/submissions/334f3ce4-fca0-4fad-ae80-2f51f36e2126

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
end NodupChain
section PathBalance
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
omit [Fintype N] in
/-- Master characterization of edge membership via `getElem?` indices. -/
private theorem mem_pairs_iff' (l : List N) {u v : N} :
    (u, v) ∈ pairs l ↔ ∃ i : ℕ, l[i]? = some u ∧ l[i + 1]? = some v := by
  unfold pairs
  rw [List.mem_toFinset, List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.getElem?_zip_eq_some] at hi
    obtain ⟨h1, h2⟩ := hi
    exact ⟨i, h1, by rw [List.getElem?_tail] at h2; exact h2⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨i, ?_⟩
    rw [List.getElem?_zip_eq_some]
    exact ⟨h1, by rw [List.getElem?_tail]; exact h2⟩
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
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
omit [Fintype N]
namespace Contrib.MaxFlowMinCut
theorem _root_.solution {R : N → N → Prop} (l : List N) (hc : l.IsChain R)
    {u v : N} (h : (u, v) ∈ pairs l) : R u v := by
  rw [mem_pairs_iff'] at h
  obtain ⟨i, h1, h2⟩ := h
  rw [List.getElem?_eq_some_iff] at h1 h2
  obtain ⟨hib, hie⟩ := h1
  obtain ⟨hib2, hie2⟩ := h2
  have := List.isChain_iff_getElem.mp hc i hib2
  rw [hie, hie2] at this
  exact this
end Contrib.MaxFlowMinCut
