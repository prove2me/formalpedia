-- Prove2me | Definitions.hex_52.hex_88.Def_P06_WeightedTreeWitnessModel
-- name    : P06_WeightedTreeWitnessModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:04:20.374214+00:00
-- url     : https://prove2.me/theorems/52882edb-50c1-5aaa-97cc-b1ac6c789045
-- title:
--   Natural leaf weights and recursive threshold witnesses on binary trees
-- statement:
--   A finite binary tree has natural numbers at the leaves. The weight of a fork with child weights x and y is max(max(x,y), min(x,y)+1). A leaf witnesses k exactly when k is at most its weight. A fork witnesses k when either child witnesses k or both children witness k−1, with subtraction truncated at zero.
-- source:
--   P06 weighted-witness draft, P06WeightedWitness.hasWitness_iff. Structural induction on the original recursive definitions.

import Mathlib.Data.Nat.Basic

namespace P06WeightedWitness

inductive Tree where
  | leaf (w : ℕ)
  | fork (a b : Tree)

def weight : Tree → ℕ
  | .leaf w => w
  | .fork a b => max (max (weight a) (weight b)) (min (weight a) (weight b) + 1)

def hasWitness : Tree → ℕ → Prop
  | .leaf w, k => k ≤ w
  | .fork a b, k =>
      hasWitness a k ∨ hasWitness b k ∨
        (hasWitness a (k-1) ∧ hasWitness b (k-1))

end P06WeightedWitness


