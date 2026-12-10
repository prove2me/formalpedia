-- Prove2me | solution 1 for SinkhornTropicalCore.walk_reduced_cost_telescopes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:07:56.384477+00:00
-- url     : https://prove2.me/submissions/16cb603d-7dbf-44e9-9551-788b4a1a149b

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution {n : Nat} (C : Fin n → Fin n → Int)
    (f : Fin n → Int) :
    ∀ (u : Fin n) (rest : List (Fin n)),
      walkCost (fun a b => reducedCost C f a b) (u :: rest) =
      walkCost C (u :: rest) - f u + f ((u :: rest).getLast (by simp))
  | u, [] => by
    simp only [walkCost, List.getLast_singleton]
    omega
  | u, [v] => by
    simp only [walkCost, reducedCost, List.getLast_cons_cons, List.getLast_singleton]
    omega
  | u, v :: w :: rest => by
    have ih := solution C f v (w :: rest)
    simp only [walkCost, reducedCost] at ih ⊢
    have hlast : (u :: v :: w :: rest).getLast (by simp) =
                 (v :: w :: rest).getLast (by simp) := rfl
    rw [hlast, ih]
    omega
