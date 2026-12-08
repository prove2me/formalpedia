-- Prove2me | solution 1 for BootstrapPercolationCore.halfspace_unique_entry_direction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:42:13.810458+00:00
-- url     : https://prove2.me/submissions/0dfac539-66e7-4b57-8bdf-8cc51fd8e306

import Definitions.hex_9a.hex_5b.Def_BootstrapPercolationCore_9GTR9V

open BootstrapPercolationCore

theorem solution {d : Nat} (x : Fin d → Int) (c0 : Fin d) (M : Int)
    (hout : M < x c0) :
    ∀ (c : Fin d) (delta : Int), (delta = 1 ∨ delta = -1) →
      (let y := fun i => if i = c then x i + delta else x i
       y c0 ≤ M → c = c0 ∧ delta = -1 ∧ x c0 = M + 1) := by
  intro c delta hdel
  dsimp only
  intro hin
  by_cases hc : c0 = c
  · subst hc
    simp only [↓reduceIte] at hin
    cases hdel with
    | inl h1 => omega
    | inr hm1 => exact ⟨rfl, hm1, by omega⟩
  · simp only [hc, ↓reduceIte] at hin
    omega
