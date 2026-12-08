-- Prove2me | solution 1 for ApproxNashCore.best_response_domination
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:12:46.387145+00:00
-- url     : https://prove2.me/submissions/4a95417a-f119-40b2-bd26-b3c3f6353693

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F
import Theorems.hex_21.hex_0c.Thm_ApproxNashCore_sumFin_le_sumFin
import Theorems.hex_e2.hex_a6.Thm_ApproxNashCore_sumFin_mul_right

open ApproxNashCore

theorem solution {n : Nat} (x u : Fin n → Int) (D M : Int)
    (hx : ∀ i, 0 ≤ x i) (hsum : sumFin x = D) (hmax : ∀ i, u i ≤ M) :
    sumFin (fun i => x i * u i) ≤ D * M := by
  have h1 : sumFin (fun i => x i * u i) ≤ sumFin (fun i => x i * M) := by
    apply sumFin_le_sumFin
    intro i
    exact Int.mul_le_mul_of_nonneg_left (hmax i) (hx i)
  rw [sumFin_mul_right, hsum] at h1
  exact h1
