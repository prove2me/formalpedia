-- Prove2me | Definitions.hex_d2.hex_88.Def_FoundationsML_MultiClass_ThresholdTree
-- name    : FoundationsML_MultiClass_ThresholdTree
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:45:34.352841+00:00
-- url     : https://prove2.me/theorems/d2880ba8-9256-4ac4-8363-f4277495c06a
-- title:
--   Binary decision trees with questions $X_i\le a$, traversal, prediction and leaf regions
-- statement:
--   Binary decision trees with numerical questions (Definition 9.5).
--
--   1. **`ThresholdTree N Y`**: a binary tree over the feature space $\mathbb R^N$. Each leaf carries a label $l\in\mathcal Y$, and each interior node carries a numerical question $X_i\le a$, given by a feature index $i\in[N]$ and a threshold $a\in\mathbb R$, together with a left and a right child.
--   2. **`route t x`**: the traversal of a point $x\in\mathbb R^N$. Starting from the root, one moves to the right child when the answer to the node question is positive ($x_i\le a$) and to the left child otherwise, until a leaf is found. The traversal is recorded as the list of moves (`true` = right).
--   3. **`leafPaths t`**: the list of traversals of all leaves of $t$.
--   4. **`predict t x`**: the label of the leaf reached by $x$.
--   5. **`region t p`**: the region of the leaf with traversal $p$, i.e. the set of points whose traversal is exactly $p$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.3, Definition 9.5 (binary decision tree) and "Prediction/partitioning", pp. 224-225

import Mathlib

namespace FoundationsML.MultiClass

/-- A binary decision tree over the feature space `ℝ^N` whose interior nodes ask numerical
questions `X_i ≤ a` and whose leaves carry labels in `Y`
(Mohri–Rostamizadeh–Talwalkar, Foundations of Machine Learning, 2nd ed., Definition 9.5). -/
inductive ThresholdTree (N : ℕ) (Y : Type) : Type
  | leaf (l : Y) : ThresholdTree N Y
  | node (i : Fin N) (a : ℝ) (left right : ThresholdTree N Y) : ThresholdTree N Y

namespace ThresholdTree

variable {N : ℕ} {Y : Type}

/-- The traversal of `x`: the list of answers (`true` = move to the right child, which happens
exactly when the answer to the node question `x_i ≤ a` is positive) until a leaf is reached. -/
noncomputable def route : ThresholdTree N Y → (Fin N → ℝ) → List Bool
  | leaf _, _ => []
  | node i a l r, x => if x i ≤ a then true :: route r x else false :: route l x

/-- The traversals (root-to-leaf answer lists) of all leaves. -/
def leafPaths : ThresholdTree N Y → List (List Bool)
  | leaf _ => [[]]
  | node _ _ l r => (leafPaths r).map (List.cons true) ++ (leafPaths l).map (List.cons false)

/-- Prediction: go down the tree until a leaf is found and return the label of that leaf. -/
noncomputable def predict : ThresholdTree N Y → (Fin N → ℝ) → Y
  | leaf y, _ => y
  | node i a l r, x => if x i ≤ a then predict r x else predict l x

/-- The region of the leaf with traversal `p`: all points whose traversal is `p`. -/
def region (t : ThresholdTree N Y) (p : List Bool) : Set (Fin N → ℝ) :=
  {x | route t x = p}

end ThresholdTree

end FoundationsML.MultiClass


