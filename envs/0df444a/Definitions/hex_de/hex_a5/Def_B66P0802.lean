-- Prove2me | Definitions.hex_de.hex_a5.Def_B66P0802
-- name    : B66P0802
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:33:45.851079+00:00
-- url     : https://prove2.me/theorems/dea58dee-278d-5881-87ea-6f55a46a15ef
-- title:
--   Explicit selector CNF and deterministic threshold-witness verifier
-- statement:
--   CNFs are lists of clauses of signed variables. Models range over full assignments to the declared variables. The construction leaves no unconstrained bits on either branch. The result is about a language, not a promise of t or t+1 solutions; it does not assert DP-completeness.
-- source:
--   Formalized research result, inventory entry P08-02.

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.OfFn
namespace ExactSatDP
abbrev CNF (V : Type) := List (List (V × Bool))
def sat {V : Type} (F : CNF V) (x : V → Bool) : Bool := F.all fun c => c.any fun l => x l.1 == l.2
def models {V : Type} [Fintype V] [DecidableEq V] (F : CNF V) : Finset (V → Bool) := Finset.univ.filter fun x => sat F x
abbrev V (n t : ℕ) := Option (Fin n ⊕ Fin t)
def input {n t : ℕ} (i : Fin n) : V n t := some (.inl i)
def opt {n t : ℕ} (j : Fin t) : V n t := some (.inr j)
def shift {n : ℕ} (t : ℕ) (F : CNF (Fin n)) : CNF (V n t) :=
  F.map (fun c => (none,false)::c.map (fun l => (input l.1,l.2))) ++
  (List.finRange t).map (fun j => [(none,false),(opt j,false)]) ++
  (List.finRange n).map (fun i => [(none,true),(input i,false)]) ++
  [[(none,true)] ++ (List.finRange t).map (fun j => (opt j,true))] ++
  ((List.finRange t).flatMap fun i => ((List.finRange t).filter fun j => i<j).map fun j => [(none,true),(opt i,false),(opt j,false)])
/-- Witnesses contain k full satisfying assignments, tested for pairwise inequality. -/
def verify {n : ℕ} (k : ℕ) (F : CNF (Fin n)) (w : Fin k → Fin n → Bool) : Bool :=
  (List.finRange k).all (fun i => sat F (w i)) && (List.finRange k).all (fun i => (List.finRange k).all fun j =>
    decide (i=j) || (List.finRange n).any (fun a => w i a != w j a))
def literals {V : Type} (F : CNF V) := (F.map List.length).sum
end ExactSatDP


