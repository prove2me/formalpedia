-- Prove2me | Definitions.hex_12.hex_9d.Def_Prove2MeFiscusGridGame
-- name    : Prove2MeFiscusGridGame
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:37:36.043638+00:00
-- url     : https://prove2.me/theorems/129d1240-3873-549c-bd59-c707ae79c4c2
-- title:
--   A first-player win on the 14-vertex ladder domination game — definitions
-- statement:
--   The ladder has horizontal edges between consecutive columns and vertical edges within a column. At every move the current player picks an unchosen vertex. The first completed dominating set wins. The recursion has one step available for each initially unchosen vertex.
-- source:
--   Fiscus, Hurlbert, Myzelev and Pence, The normal-play dominating set game on graphs, Conjecture 24, https://arxiv.org/html/2504.03448v2#S5

import Mathlib

namespace Prove2MeFiscusGridGame

abbrev Vertex := Fin 2 × Fin 7

def Adj (u v : Vertex) : Prop :=
  (u.1=v.1 ∧ Nat.dist u.2.val v.2.val=1) ∨ (u.1≠v.1 ∧ u.2=v.2)

def Dominates (S : Finset Vertex) : Prop :=
  ∀ v, v ∈ S ∨ ∃ w ∈ S, Adj v w

def Wins : ℕ → Finset Vertex → Prop
  | 0, _ => False
  | k+1, S => ¬ Dominates S ∧
      ∃ v : Vertex, v ∉ S ∧ (Dominates (insert v S) ∨ ¬ Wins k (insert v S))

def OpeningWins (v : Vertex) : Prop :=
  Dominates {v} ∨ ¬ Wins 13 {v}

end Prove2MeFiscusGridGame


