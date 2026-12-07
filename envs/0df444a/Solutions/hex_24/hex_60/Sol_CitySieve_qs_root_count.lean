-- Prove2me | solution 1 for CitySieve.qs_root_count
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:32:24.01604+00:00
-- url     : https://prove2.me/submissions/9fb7b4f1-4f87-46bc-aa45-9bba1a96a9aa

import Mathlib
import Definitions.hex_b8.hex_62.Def_CitySieve


namespace CitySieve

theorem qs_root_count' (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n m : ℤ) :
    ((Finset.univ.filter fun x : ZMod p => (x + m) ^ 2 = (n : ZMod p)).card : ℤ) =
      1 + legendreSym p n := by
  classical
  rw [add_comm, ← legendreSym.card_sqrts p hp n]
  congr 1
  rw [Set.toFinset_ofPred]
  refine Finset.card_bij (fun x _ => x + m) (by simp) (by intro a _ b _ h; simpa using h) ?_
  intro y hy
  exact ⟨y - m, by simpa using hy, by ring⟩

end CitySieve

open CitySieve


theorem solution (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n m : ℤ) :
    ((Finset.univ.filter fun x : ZMod p => (x + m) ^ 2 = (n : ZMod p)).card : ℤ) =
      1 + legendreSym p n := by
  apply CitySieve.qs_root_count' <;> assumption
