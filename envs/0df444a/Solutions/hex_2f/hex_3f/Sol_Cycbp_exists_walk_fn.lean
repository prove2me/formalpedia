-- Prove2me | solution 1 for Cycbp.exists_walk_fn
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:53:07.647033+00:00
-- url     : https://prove2.me/submissions/723ae42c-41e0-4e7d-8a8a-bbb9c2bd170e

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

open Cycbp
open SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A walk through `f i, f (i+1), …, f (i+n)`. -/
theorem solution (f : ℕ → V) : ∀ (n i : ℕ),
    (∀ t, t < n → G.Adj (f (i + t)) (f (i + t + 1))) →
      ∃ p : G.Walk (f i) (f (i + n)), p.support = (List.range (n + 1)).map (fun t => f (i + t))
  | 0, i, _ => ⟨Walk.nil, by simp⟩
  | n + 1, i, h => by
    obtain ⟨p, hp⟩ := solution f n (i + 1) (fun t ht => by
      have e1 : i + 1 + t = i + (t + 1) := by omega
      rw [e1]
      exact h (t + 1) (by omega))
    have h0 : G.Adj (f i) (f (i + 1)) := by simpa using h 0 (by omega)
    refine ⟨(Walk.cons h0 p).copy rfl (congrArg f (by omega)), ?_⟩
    rw [Walk.support_copy, Walk.support_cons, hp, List.range_succ_eq_map (n := n + 1)]
    simp only [List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply]
    congr 1
    omega
