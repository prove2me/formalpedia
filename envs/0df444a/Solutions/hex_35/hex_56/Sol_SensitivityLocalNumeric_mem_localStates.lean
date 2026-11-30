-- Prove2me | solution 1 for SensitivityLocalNumeric.mem_localStates
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:55:22.733951+00:00
-- url     : https://prove2.me/submissions/bcefd782-09a6-4384-ade1-bf049bbf04c4

import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityLocalNumeric
end SensitivityLocalNumeric


/-!
Finite local recurrence evaluator at the exact literal profiles. Heights are
one greater than the source's exact ranks, with zero denoting no accepted rank.
All ordered target pairs and all guard lists of length at most two are covered.
These definitions describe numeric certificates; semantic cost soundness is
provided separately by the event-set lemmas.
-/
open SensitivityLocalNumeric


theorem _root_.solution (r : Recipe) (n : Fin 12) (s : State) :
    s ∈ localStates r n ↔ AdmissibleState r n s  := by
  have hg : ∀ (L : List ℕ) (g : List ℕ), g ∈ guardLists L ↔ g.length ≤ 2 ∧ ∀ h ∈ g, h ∈ L := by
    intro L g
    unfold guardLists
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ((rfl | ⟨a, ha, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) <;> simp_all
    · rintro ⟨hl, hm⟩
      match g, hl, hm with
      | [], _, _ => simp
      | [a], _, hm => exact Or.inl (Or.inr ⟨a, hm a (by simp), rfl⟩)
      | [a,b], _, hm => exact Or.inr ⟨a, hm a (by simp), b, hm b (by simp), rfl⟩
      | _ :: _ :: _ :: _, hl, _ => simp at hl
  have ht : ∀ a, a ∈ targetHeights ↔ 5 < a ∧ a ≤ 12 := by
    intro a
    unfold targetHeights
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; omega
    · intro h; exact ⟨a - 6, by omega, by omega⟩
  have hgh : ∀ h, h ∈ guardHeights r n ↔ r.soft n < h ∧ h ≤ 12 := by
    intro h
    unfold guardHeights
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    omega
  obtain ⟨a, b, g⟩ := s
  unfold localStates AdmissibleState
  simp only [List.mem_flatMap, List.mem_map, State.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', g', hg', rfl, rfl, rfl⟩
    rw [hg] at hg'
    rw [ht] at ha'
    refine ⟨ha'.1, ha'.2, ?_⟩
    cases hu : r.unary
    · rw [hu] at hb'
      simp only [Bool.false_eq_true, if_false] at hb'
      rw [ht] at hb'
      exact ⟨hb'.1, hb'.2, hg'.1, fun h hh => (hgh h).1 (hg'.2 h hh), by simp⟩
    · rw [hu] at hb'
      simp only [if_true, List.mem_singleton] at hb'
      subst hb'
      exact ⟨ha'.1, ha'.2, hg'.1, fun h hh => (hgh h).1 (hg'.2 h hh), by simp⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨a, (ht a).2 ⟨h1, h2⟩, b, ?_, g, (hg _ _).2 ⟨h5, fun h hh => (hgh h).2 (h6 h hh)⟩, rfl, rfl, rfl⟩
    cases hu : r.unary
    · simpa using (ht b).2 ⟨h3, h4⟩
    · simpa using (h7 hu).symm


