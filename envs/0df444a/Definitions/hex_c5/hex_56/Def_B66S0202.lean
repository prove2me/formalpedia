-- Prove2me | Definitions.hex_c5.hex_56.Def_B66S0202
-- name    : B66S0202
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:36:46.392053+00:00
-- url     : https://prove2.me/theorems/c55625c2-f711-58b1-9834-6e3007428137
-- title:
--   Synthetic single-mark query trees and per-input budgets
-- statement:
--   A decision tree queries independent finite coordinates and chooses no, yes, or abstention. The mixture weights sum to one; budgets and unconditional error are bounded separately for every input. This is a finite abstract decision model.
-- source:
--   Formalized research result, inventory entry S02-02.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SingleMarkRisk

inductive Verdict where | no | yes | abstain deriving DecidableEq
inductive Tree (n : Nat) where | leaf (r : Verdict) | query (i : Fin n) (miss hit : Tree n)

def action {n : Nat} : Tree n → Option (Fin n) → Verdict
  | .leaf r, _ => r
  | .query i miss hit, s => if s = some i then action hit s else action miss s

def steps {n : Nat} : Tree n → Option (Fin n) → Nat
  | .leaf _, _ => 0
  | .query i miss hit, s => (if s = some i then steps hit s else steps miss s) + 1

def trace0 {n : Nat} : Tree n → List (Fin n)
  | .leaf _ => [] | .query i miss _ => i :: trace0 miss

def error {n : Nat} (t : Tree n) (s : Option (Fin n)) : ℝ :=
  if action t s = (if s.isSome then .no else .yes) then 1 else 0

def reject {n : Nat} (t : Tree n) (s : Option (Fin n)) : ℝ := if action t s = .abstain then 1 else 0

/-- Randomized algorithms are finite mixtures of deterministic adaptive trees, with real mixing weights.
All three constraints concern every promised input separately; errors are unconditional. -/
def feasible (n : Nat) (q δ e : ℝ) : Prop := ∃ (m : Nat) (w : Fin m → ℝ) (t : Fin m → Tree n),
  (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ ∀ s : Option (Fin n),
    (∑ j, w j * steps (t j) s) ≤ q ∧ (∑ j, w j * reject (t j) s) ≤ δ ∧ (∑ j, w j * error (t j) s) ≤ e

end SingleMarkRisk


