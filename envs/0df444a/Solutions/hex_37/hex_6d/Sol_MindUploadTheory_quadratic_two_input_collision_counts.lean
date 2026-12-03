-- Prove2me | solution 1 for MindUploadTheory.quadratic_two_input_collision_counts
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:00:47.275152+00:00
-- url     : https://prove2.me/submissions/9e42faa2-28fd-488d-ae7c-98cb3240a2cb

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem solution :
    let response : Fin 25 → ℤ → ℤ := fun i u =>
      (((i.val / 5 : ℕ) : ℤ) - 2) * u + (((i.val % 5 : ℕ) : ℤ) - 2) * u^2
    let count : ℤ → ℤ → ℕ := fun u v =>
      ((Finset.univ : Finset (Fin 25 × Fin 25)).filter (fun p =>
        p.1 < p.2 ∧ response p.1 u = response p.2 u ∧
          response p.1 v = response p.2 v)).card
    count 1 1 = 30 ∧ count 1 (-1) = 0 := by
  decide

