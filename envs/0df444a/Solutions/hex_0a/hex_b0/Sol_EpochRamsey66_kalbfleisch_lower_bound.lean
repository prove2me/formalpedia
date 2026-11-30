-- Prove2me | solution 1 for EpochRamsey66.kalbfleisch_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-11-28T06:42:00.595202+00:00
-- url     : https://prove2.me/submissions/a290f416-2ba4-4857-9137-766bf31137af

import Mathlib
import Definitions.hex_85.hex_c8.Def_Ramsey55Types
import Theorems.hex_1c.hex_90.Thm_KernelRamsey_bound_r66

open scoped Classical

/-- A 2-coloring of K_101 with no monochromatic 6-set, obtained from the already-proved
`KernelRamsey.bound_r66` (the Paley graph on 101 vertices has no 6-clique, and neither does
its complement). Red/true marks an edge of the graph `G`, blue/false an edge of its
complement. -/
theorem solution :
    ∃ χ : Ramsey55.Coloring 101,
      ∀ S : Finset (Fin 101), S.card = 6 → ¬ Ramsey55.isMonochromatic χ S := by
  classical
  obtain ⟨G, hG, hGc⟩ := KernelRamsey.bound_r66
  refine ⟨fun i j => decide (G.Adj i j), fun S hS hmono => ?_⟩
  rcases hmono with hred | hblue
  · -- every pair in S is an edge of G: S is a 6-clique of G
    apply hG
    refine ⟨?_, hS⟩
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · simpa using hred i hi j hj hlt
    · have h1 : G.Adj j i := by simpa using hred j hj i hi hlt
      simpa using h1.symm
  · -- every pair in S is a non-edge of G: S is a 6-clique of Gᶜ
    apply hGc
    refine ⟨?_, hS⟩
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 := hblue i hi j hj hlt
      simp only [decide_eq_false_iff_not] at h1
      exact ⟨hij, h1⟩
    · have h1 := hblue j hj i hi hlt
      simp only [decide_eq_false_iff_not] at h1
      exact ⟨hij, fun h => h1 h.symm⟩
