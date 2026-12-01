-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.pairs_antisymm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:07.804144+00:00
-- url     : https://prove2.me/submissions/8091903b-3d0d-498f-9dfb-569d971eb67f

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
theorem _root_.solution (l : List N) (hnd : l.Nodup) {u v : N}
    (h : (u, v) ∈ pairs l) : (v, u) ∉ pairs l := by
  rw [mem_pairs_iff'] at h
  rw [mem_pairs_iff']
  rintro ⟨j, hj1, hj2⟩
  obtain ⟨i, hi1, hi2⟩ := h
  rw [List.getElem?_eq_some_iff] at hi1 hi2 hj1 hj2
  obtain ⟨hib, hie⟩ := hi1
  obtain ⟨hib2, hie2⟩ := hi2
  obtain ⟨hjb, hje⟩ := hj1
  obtain ⟨hjb2, hje2⟩ := hj2
  -- l[i] = u, l[i+1] = v, l[j] = v, l[j+1] = u
  -- from l[i+1] = v = l[j]: i+1 = j; from l[j+1] = u = l[i]: j+1 = i
  have e1 : i + 1 = j := hnd.getElem_inj_iff.mp (by rw [hie2, hje])
  have e2 : j + 1 = i := hnd.getElem_inj_iff.mp (by rw [hje2, hie])
  omega
end Contrib.MaxFlowMinCut
