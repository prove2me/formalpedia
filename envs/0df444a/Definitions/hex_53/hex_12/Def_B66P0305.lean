-- Prove2me | Definitions.hex_53.hex_12.Def_B66P0305
-- name    : B66P0305
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:29:04.663234+00:00
-- url     : https://prove2.me/theorems/5312803f-0eb8-56c3-abda-e62e949a7422
-- title:
--   Finite fair-bit mixtures of deterministic adaptive query trees
-- statement:
--   Each element of a finite seed set of cardinality 2^b is equally likely. A leaf outputs a Boolean answer and internal nodes follow membership answers. The hard budget bounds every seed tree separately, and both the empty input and each singleton input have separate error constraints.
-- source:
--   Formalized research result, inventory entry P03-05.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Real.Basic

namespace CriticalBudget

/-- Exact probabilities implementable by finitely many fair bits. -/
def dyadic (e : ℝ) := ∃ b a : ℕ, e * ((2^b : ℕ):ℝ) = a

inductive Test (M : ℕ) where
  | leaf (present : Bool)
  | ask (i : Fin M) (hit nohit : Test M)
def depth {M : ℕ} : Test M → ℕ
  | .leaf _ => 0
  | .ask _ a b => max (depth a) (depth b)+1
def run {M : ℕ} (x : Finset (Fin M)) : Test M → Bool
  | .leaf v => v
  | .ask i a b => if i∈x then run x a else run x b

def feasible (M q : ℕ) (e : ℝ) := ∃ (b : ℕ) (I : Type) (s : Finset I) (tree : I → Test M),
  s.card=2^b ∧ (∀ j ∈ s, depth (tree j)≤q) ∧
  ((s.filter (fun j => run ∅ (tree j))).card : ℝ) ≤ e*(2^b:ℕ) ∧
  ∀ i : Fin M, ((s.filter (fun j => !(run {i} (tree j)))).card : ℝ) ≤ e*(2^b:ℕ)

end CriticalBudget


