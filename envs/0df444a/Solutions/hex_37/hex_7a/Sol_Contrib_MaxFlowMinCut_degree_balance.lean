-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.degree_balance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:08.979505+00:00
-- url     : https://prove2.me/submissions/5ddfdc2a-8135-478a-b547-bc61ab6501ab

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
private theorem out_card (l : List N) (hnd : l.Nodup) (u : N) :
    (univ.filter (fun v => (u, v) ∈ pairs l)).card = if POut l u then 1 else 0 := by
  by_cases hP : POut l u
  · rw [if_pos hP]
    obtain ⟨i, hilt, hiu⟩ := hP
    have hi1 : i + 1 < l.length := hilt
    -- successor value
    set v0 := l[i + 1] with hv0
    rw [Finset.card_eq_one]
    refine ⟨v0, ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_pairs_iff']
      exact ⟨i, hiu, by rw [List.getElem?_eq_some_iff]; exact ⟨hi1, rfl⟩⟩
    · intro v hv
      rw [Finset.mem_filter, mem_pairs_iff'] at hv
      obtain ⟨_, j, hj1, hj2⟩ := hv
      rw [List.getElem?_eq_some_iff] at hiu hj1
      obtain ⟨hib, hie⟩ := hiu
      obtain ⟨hjb, hje⟩ := hj1
      have : j = i := hnd.getElem_inj_iff.mp (by rw [hje, hie])
      subst this
      rw [List.getElem?_eq_some_iff] at hj2
      obtain ⟨_, hjv⟩ := hj2
      rw [hv0, ← hjv]
  · rw [if_neg hP]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    rw [mem_pairs_iff']
    rintro ⟨i, hiu, hiv⟩
    apply hP
    rw [List.getElem?_eq_some_iff] at hiv
    obtain ⟨hib, _⟩ := hiv
    exact ⟨i, hib, hiu⟩
private theorem in_card (l : List N) (hnd : l.Nodup) (u : N) :
    (univ.filter (fun v => (v, u) ∈ pairs l)).card = if PIn l u then 1 else 0 := by
  by_cases hP : PIn l u
  · rw [if_pos hP]
    obtain ⟨i, hilt, hiu⟩ := hP
    have hi0 : i < l.length := by omega
    set v0 := l[i] with hv0
    rw [Finset.card_eq_one]
    refine ⟨v0, ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_pairs_iff']
      exact ⟨i, by rw [List.getElem?_eq_some_iff]; exact ⟨hi0, rfl⟩, hiu⟩
    · intro v hv
      rw [Finset.mem_filter, mem_pairs_iff'] at hv
      obtain ⟨_, j, hj1, hj2⟩ := hv
      rw [List.getElem?_eq_some_iff] at hiu hj2
      obtain ⟨hib, hie⟩ := hiu
      obtain ⟨hjb, hje⟩ := hj2
      have : j + 1 = i + 1 := hnd.getElem_inj_iff.mp (by rw [hje, hie])
      have hji : j = i := by omega
      subst hji
      rw [List.getElem?_eq_some_iff] at hj1
      obtain ⟨_, hjv⟩ := hj1
      rw [hv0, ← hjv]
  · rw [if_neg hP]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    rw [mem_pairs_iff']
    rintro ⟨i, hiv, hiu⟩
    apply hP
    obtain ⟨hi1, _⟩ := List.getElem?_eq_some_iff.mp hiu
    exact ⟨i, hi1, hiu⟩
omit [Fintype N] [DecidableEq N] in
/-- `POut` is equivalent to: `u` occurs and is not the last element. -/
private theorem pout_iff (l : List N) (hnd : l.Nodup) (u : N) :
    POut l u ↔ (u ∈ l ∧ l.getLast? ≠ some u) := by
  constructor
  · rintro ⟨i, hilt, hiu⟩
    have hmem : u ∈ l := List.mem_iff_getElem?.mpr ⟨i, hiu⟩
    refine ⟨hmem, ?_⟩
    intro hlast
    rw [List.getLast?_eq_getElem?] at hlast
    rw [List.getElem?_eq_some_iff] at hiu hlast
    obtain ⟨hib, hie⟩ := hiu
    obtain ⟨hlb, hle⟩ := hlast
    have : i = l.length - 1 := hnd.getElem_inj_iff.mp (by rw [hie, hle])
    omega
  · rintro ⟨hmem, hlast⟩
    rw [List.mem_iff_getElem?] at hmem
    obtain ⟨i, hiu⟩ := hmem
    rw [List.getElem?_eq_some_iff] at hiu
    obtain ⟨hib, hie⟩ := hiu
    refine ⟨i, ?_, by rw [List.getElem?_eq_some_iff]; exact ⟨hib, hie⟩⟩
    -- i ≠ length-1 since otherwise it's the last element
    by_contra hcon
    push Not at hcon
    have hi : i = l.length - 1 := by omega
    apply hlast
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff]
    subst hi
    exact ⟨by omega, hie⟩
omit [Fintype N] [DecidableEq N] in
/-- `PIn` is equivalent to: `u` occurs and is not the first element. -/
private theorem pin_iff (l : List N) (hnd : l.Nodup) (u : N) :
    PIn l u ↔ (u ∈ l ∧ l.head? ≠ some u) := by
  constructor
  · rintro ⟨i, hilt, hiu⟩
    have hmem : u ∈ l := List.mem_iff_getElem?.mpr ⟨i + 1, hiu⟩
    refine ⟨hmem, ?_⟩
    intro hhead
    rw [List.head?_eq_getElem?] at hhead
    rw [List.getElem?_eq_some_iff] at hiu hhead
    obtain ⟨hib, hie⟩ := hiu
    obtain ⟨hhb, hhe⟩ := hhead
    have : i + 1 = 0 := hnd.getElem_inj_iff.mp (by rw [hie, hhe])
    omega
  · rintro ⟨hmem, hhead⟩
    rw [List.mem_iff_getElem?] at hmem
    obtain ⟨j, hju⟩ := hmem
    rw [List.getElem?_eq_some_iff] at hju
    obtain ⟨hjb, hje⟩ := hju
    -- j ≠ 0
    have hj0 : j ≠ 0 := by
      intro h0
      apply hhead
      rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff]
      subst h0
      exact ⟨by omega, hje⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact ⟨i, by omega, by rw [List.getElem?_eq_some_iff]; exact ⟨hjb, hje⟩⟩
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
namespace Contrib.MaxFlowMinCut
theorem _root_.solution (l : List N) (hnd : l.Nodup) (u : N) :
    (∑ v, (if (u, v) ∈ pairs l then (1 : ℝ) else 0))
      - (∑ v, if (v, u) ∈ pairs l then (1 : ℝ) else 0)
    = (if l.head? = some u then (1 : ℝ) else 0) - (if l.getLast? = some u then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole, Finset.sum_boole]
  rw [out_card l hnd u, in_card l hnd u]
  simp only [pout_iff l hnd u, pin_iff l hnd u]
  -- Now everything is in terms of membership and head?/getLast?
  by_cases hmem : u ∈ l
  · -- u ∈ l
    have hne : l ≠ [] := by rintro rfl; simp at hmem
    by_cases hhead : l.head? = some u <;> by_cases hlast : l.getLast? = some u <;>
      simp [hmem, hhead, hlast]
  · -- u ∉ l : head? and getLast? cannot be some u
    have h1 : l.head? ≠ some u := by
      intro h; exact hmem (List.mem_of_mem_head? h)
    have h2 : l.getLast? ≠ some u := by
      intro h; exact hmem (List.mem_of_mem_getLast? h)
    simp [hmem, h1, h2]
end Contrib.MaxFlowMinCut
