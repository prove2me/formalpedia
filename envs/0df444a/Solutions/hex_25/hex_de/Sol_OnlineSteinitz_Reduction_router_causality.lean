-- Prove2me | solution 1 for OnlineSteinitz.Reduction.router_causality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:37:35.372512+00:00
-- url     : https://prove2.me/submissions/8b164097-14fe-4146-9950-78aa2bd714b9

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators

namespace OnlineSteinitz.Reduction.CausalAux
open OnlineSteinitz.Reduction

theorem place_placed {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (r : Run T E) (x : E) :
    ∃ p, (place rules ω r x).placed = r.placed ++ [p] := ⟨_, rfl⟩

theorem foldl_placed {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (l : List E) : ∀ (r : Run T E),
    ∃ L : List (ℕ × E), (l.foldl (place rules ω) r).placed = r.placed ++ L ∧
      L.length = l.length := by
  induction l with
  | nil => intro r; exact ⟨[], by simp, rfl⟩
  | cons x l ih =>
    intro r
    obtain ⟨p, hp⟩ := place_placed rules ω r x
    obtain ⟨L, hL, hlen⟩ := ih (place rules ω r x)
    refine ⟨p :: L, ?_, by simp [hlen]⟩
    simp only [List.foldl_cons]
    rw [hL, hp]; simp

theorem execute_length {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (l : List E) : (execute rules ω l).placed.length = l.length := by
  obtain ⟨L, hL, hlen⟩ := foldl_placed rules ω l (emptyRun T E)
  unfold execute; rw [hL, List.length_append, hlen]; simp [emptyRun]

end OnlineSteinitz.Reduction.CausalAux

open OnlineSteinitz.Reduction OnlineSteinitz.Reduction.CausalAux

theorem solution {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (xs ys : List E) (n : ℕ) (hn : n ≤ xs.length) :
    (execute rules ω xs).placed.take n = (execute rules ω (xs.take n)).placed ∧
      (xs.take n = ys.take n →
        (execute rules ω (xs.take n)).placed = (execute rules ω (ys.take n)).placed) := by
  refine ⟨?_, fun h => by rw [h]⟩
  have hsplit : execute rules ω xs =
      (xs.drop n).foldl (place rules ω) (execute rules ω (xs.take n)) := by
    unfold execute
    conv_lhs => rw [← List.take_append_drop n xs]
    rw [List.foldl_append]
  obtain ⟨L, hL, -⟩ := foldl_placed rules ω (xs.drop n) (execute rules ω (xs.take n))
  rw [hsplit, hL]
  have hlen : (execute rules ω (xs.take n)).placed.length = n := by
    rw [execute_length]; simp [hn]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
