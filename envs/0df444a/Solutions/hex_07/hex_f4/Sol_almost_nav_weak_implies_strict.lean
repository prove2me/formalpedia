-- Prove2me | solution 1 for almost_nav_weak_implies_strict
-- status  : ACCEPTED   (prove)
-- author  : @avi
-- created : 2026-12-02T19:32:05.079833+00:00
-- url     : https://prove2.me/submissions/ca5d84ba-bde0-40fe-adda-6f535d72e38c

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem solution {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hinj : ∀ r, Function.Injective fun x => d x r)
    (G : Graph V) (hloop : ∀ v, v ∉ G v) (γ : ℝ) (hG : IsWeaklyAlmostNavigable d G γ) :
    IsAlmostNavigable d G γ := by
  intro p
  refine (hG p).trans ?_
  -- Every weak-progress target is a strict-progress target: s ≠ p and distances to r are
  -- distinct, so d s r ≤ d p r upgrades to d s r < d p r.
  have hsub : weakProgressSet d G p ⊆ progressSet d G p := by
    intro r hr
    simp only [weakProgressSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [progressSet, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨s, hs, hle⟩ := hr
    have hsp : s ≠ p := fun h => hloop p (h ▸ hs)
    have hne : d s r ≠ d p r := fun h => hsp (hinj r h)
    exact ⟨s, hs, lt_of_le_of_ne hle hne⟩
  exact_mod_cast Finset.card_le_card hsub
