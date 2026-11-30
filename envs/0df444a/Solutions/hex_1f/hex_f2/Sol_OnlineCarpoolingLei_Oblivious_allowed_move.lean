-- Prove2me | solution 1 for OnlineCarpoolingLei.Oblivious.allowed_move
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:42:58.436092+00:00
-- url     : https://prove2.me/submissions/b20dcba2-2aa4-4110-ae56-8b7d408e3dad

import Mathlib
import Definitions.hex_5a.hex_96.Def_OnlineCarpoolingLei_Oblivious_OneDimTransform
namespace OnlineCarpoolingLei.Oblivious
theorem A51_convex_continuous (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) : Continuous g :=
  continuousOn_univ.mp (hg.continuousOn isOpen_univ)
theorem A51_slideMin_attained (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (z : ℝ) :
    ∃ s ∈ Set.Icc (z - 2) (z + 2), slideMin g z = g s ∧ ∀ t ∈ Set.Icc (z - 2) (z + 2), g s ≤ g t := by
  have hc := A51_convex_continuous g hg
  obtain ⟨s, hs, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (z - 2) (z + 2))).exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith)) hc.continuousOn
  refine ⟨s, hs, ?_, fun t ht => hmin ht⟩
  unfold slideMin
  have hl : IsLeast (g '' Set.Icc (z - 2) (z + 2)) (g s) := by
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩; exact hmin ht
  exact hl.csInf_eq
theorem A51_kappa_eq_of_isMinOn (g : ℝ → ℝ) (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-27 : ℝ) 27)
    (hmin : IsMinOn (fun η => max (g (η - 2)) (g (η + 2))) (Set.Icc (-27 : ℝ) 27) ξ) :
    kappa g = max (g (ξ - 2)) (g (ξ + 2)) := by
  unfold kappa
  refine IsLeast.csInf_eq ⟨⟨ξ, hξ, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩; exact hmin ht
end OnlineCarpoolingLei.Oblivious
open OnlineCarpoolingLei.Oblivious
theorem solution (g : ℝ → ℝ) (_hg_nonneg : ∀ s, 0 ≤ g s) (hg_convex : ConvexOn ℝ Set.univ g)
    (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-27 : ℝ) 27)
    (hmin : IsMinOn (fun η => max (g (η - 2)) (g (η + 2))) (Set.Icc (-27 : ℝ) 27) ξ) :
    (∀ z : ℝ, ξ ≤ z → g (z - 2) ≤ psi1 g z) ∧
    (∀ z : ℝ, z ≤ ξ → g (z + 2) ≤ psi1 g z) ∧
    (∀ z : ℝ, g (z - 2) ≤ psi1 g z ∨ g (z + 2) ≤ psi1 g z) ∧
    (∀ z : ℝ, 27 < z → g (z - 2) ≤ psi1 g z) ∧
    (∀ z : ℝ, z < -27 → g (z + 2) ≤ psi1 g z) := by
  have hk := A51_kappa_eq_of_isMinOn g ξ hξ hmin
  have h1 : ∀ z : ℝ, ξ ≤ z → g (z - 2) ≤ psi1 g z := by
    intro z hz
    obtain ⟨s, hs, hF, _⟩ := A51_slideMin_attained g hg_convex z
    have := hg_convex.le_max_of_mem_Icc (Set.mem_univ (ξ - 2)) (Set.mem_univ s)
      (z := z - 2) ⟨by linarith, hs.1⟩
    unfold psi1; rw [hk, hF]
    calc g (z - 2) ≤ max (g (ξ - 2)) (g s) := this
      _ ≤ max (max (g (ξ - 2)) (g (ξ + 2))) (g s) :=
          max_le_max (le_max_left _ _) le_rfl
  have h2 : ∀ z : ℝ, z ≤ ξ → g (z + 2) ≤ psi1 g z := by
    intro z hz
    obtain ⟨s, hs, hF, _⟩ := A51_slideMin_attained g hg_convex z
    have := hg_convex.le_max_of_mem_Icc (Set.mem_univ s) (Set.mem_univ (ξ + 2))
      (z := z + 2) ⟨hs.2, by linarith⟩
    unfold psi1; rw [hk, hF]
    calc g (z + 2) ≤ max (g s) (g (ξ + 2)) := this
      _ ≤ max (max (g (ξ - 2)) (g (ξ + 2))) (g s) := by
          rw [max_comm (max _ _) (g s)]
          exact max_le_max le_rfl (le_max_right _ _)
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro z
    rcases le_total ξ z with h | h
    · exact Or.inl (h1 z h)
    · exact Or.inr (h2 z h)
  · intro z hz; exact h1 z (by linarith [hξ.2])
  · intro z hz; exact h2 z (by linarith [hξ.1])
