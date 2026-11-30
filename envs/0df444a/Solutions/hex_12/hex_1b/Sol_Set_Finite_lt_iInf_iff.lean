-- Prove2me | solution 1 for Set.Finite.lt_iInf_iff
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T12:32:21.624079+00:00
-- url     : https://prove2.me/submissions/768409b0-9ba2-4412-8b4c-4077af4195ed

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed



variable {α ι : Type*} [CompleteLinearOrder α]

-- Move those next to the ciInf/ciSup versions

set_option autoImplicit false

theorem solution {α ι : Type*} [CompleteLinearOrder α]
    {s : Set ι} {f : ι → α} (h : s.Nonempty) (hs : s.Finite) {a : α} :
    a < ⨅ i ∈ s, f i ↔ ∀ x ∈ s, a < f x := by
  have hne : hs.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by simpa using hx⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image hs.toFinset f hne
  have hi' : i ∈ s := by simpa using hi
  have hmin' : ∀ b ∈ s, f i ≤ f b := by
    intro b hb
    exact hmin b (by simpa using hb)
  have hge : (⨅ j, ⨅ (_ : j ∈ s), f j) ≤ f i := (iInf_le _ i).trans (iInf_le _ hi')
  have hle : f i ≤ (⨅ j, ⨅ (_ : j ∈ s), f j) := by
    refine le_iInf (fun j => ?_)
    by_cases hj : j ∈ s
    · exact le_iInf (fun _ => hmin' j hj)
    · simp [hj]
  have heq : (⨅ j, ⨅ (_ : j ∈ s), f j) = f i := le_antisymm hge hle
  constructor
  · intro ha x hx
    exact lt_of_lt_of_le ha ((iInf_le _ x).trans (iInf_le _ hx))
  · intro ha
    rw [heq]
    exact ha i hi'

