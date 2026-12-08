-- Prove2me | Definitions.hex_63.hex_7e.Def_Prove2MeMisereDominationGame
-- name    : Prove2MeMisereDominationGame
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:04.584987+00:00
-- url     : https://prove2.me/theorems/637e45e0-dff9-5c8e-a27e-f0c5e0c25cab
-- title:
--   Exact outcomes for the misère domination game on paths and cycles — definitions
-- statement:
--   The state is the set already dominated. A move adds a closed neighborhood and must strictly increase the state. The player to move wins on a full state, since the previous player made the last move. Starting with n units of recursion fuel is sufficient because every move adds a vertex.
-- source:
--   Brito–Marcilon–Martins–Sampaio, Question 2, path and cycle clause, https://arxiv.org/html/2502.13118v4#S7

import Mathlib

namespace Prove2MeMisereDominationGame

def pathEdge (n : ℕ) (u v : Fin n) : Prop :=
  u.val+1=v.val ∨ v.val+1=u.val

def cycleEdge (n : ℕ) (u v : Fin n) : Prop :=
  pathEdge n u v ∨ (u.val+1=n ∧ v.val=0) ∨ (v.val+1=n ∧ u.val=0)

def nextDominated {V : Type*} (E : V → V → Prop) (S : Set V) (v : V) : Set V :=
  S ∪ {u | u=v ∨ E v u}

def wins {V : Type*} (fuel : ℕ) (E : V → V → Prop) (S : Set V) : Prop :=
  match fuel with
  | 0 => True
  | k+1 => S=Set.univ ∨ ∃ v, S ⊂ nextDominated E S v ∧ ¬ wins k E (nextDominated E S v)

end Prove2MeMisereDominationGame


