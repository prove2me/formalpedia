-- Prove2me | solution 1 for Sublemma.MO.mo_389219_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:56.659832+00:00
-- url     : https://prove2.me/submissions/99c1f7c9-e5d9-4681-bb05-36b9d6c544aa

import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Definitions.hex_c4.hex_21.Def_Sublemma_Defs_mo_389219

set_option autoImplicit false

open Sublemma.Defs.mo_389219

theorem solution : ∀ n : ℕ, ∃! p : ℂ × ℂ, (F^[n]) p = (0, 0) := by
  intro n
  let G : ℂ × ℂ → ℂ × ℂ := fun q => (q.2, 5 * (q.2 ^ 2 - 1 - q.1))
  have hFG : Function.LeftInverse F G := by
    intro q
    simp only [F, G]
    ext <;> simp
    ring
  have hGF : Function.LeftInverse G F := by
    intro p
    simp only [F, G]
    ext <;> simp
    ring
  refine ⟨G^[n] (0, 0), (hFG.iterate n) (0, 0), fun p hp => ?_⟩
  apply (hGF.injective.iterate n)
  rw [hp, (hFG.iterate n) (0, 0)]
