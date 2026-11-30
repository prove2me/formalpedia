-- Prove2me | solution 1 for HypRecov.theorem_D_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:19:31.712723+00:00
-- url     : https://prove2.me/submissions/45a35fdf-610d-4439-a62b-f6926c1d3b3c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_68.hex_f5.Def_HypRecov_IsCorrect
import Definitions.hex_64.hex_89.Def_HypRecov_SketchGuarantee
import Theorems.hex_66.hex_9c.Thm_HypRecov_theorem_D_1_a
import Theorems.hex_1c.hex_a3.Thm_HypRecov_theorem_D_1_b

open HypRecov

theorem solution :
    (∃ (A : LinearSketch) (C c : ℕ), ∀ (n r : ℕ) (η : ℝ), 2 ≤ r → r ≤ n → 0 < η → η < 1 →
      SketchGuarantee A C c n r 2 (n * r) η 2 (fun E out => IsCorrectList E 2 out)) ∧
    ∀ n r : ℕ, 2 ≤ r → 2 * r ≤ n →
      ∃ E E' : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = r) ∧ (∀ e ∈ E', e.card = r) ∧
        (∀ A : Finset (Fin n), A.card = 1 →
          (E.filter (fun e => A ⊆ e)).card = (E'.filter (fun e => A ⊆ e)).card) ∧
        crisp E 2 ≠ crisp E' 2 :=
  ⟨HypRecov.theorem_D_1_a, HypRecov.theorem_D_1_b⟩
