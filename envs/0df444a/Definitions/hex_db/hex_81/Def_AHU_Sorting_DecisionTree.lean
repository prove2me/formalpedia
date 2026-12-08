-- Prove2me | Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
-- name    : AHU_Sorting_DecisionTree
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:00.834865+00:00
-- url     : https://prove2.me/theorems/db819775-0310-548c-9bd5-4da5de0fb9ed
-- title:
--   Comparison decision trees on n inputs; the leaf reached, its path, its depth, the height, reachable leaves (§1.5, §3.3)
-- statement:
--   Let $n\ge 0$. A **(comparison) decision tree** on inputs $a_1,\dots,a_n$ is a binary tree whose interior vertices each compare two inputs $a_i$, $a_j$ and have a left and a right son, and whose leaves carry outputs. On an input of elements of a linearly ordered set, control starts at the root; at a vertex comparing $a_i$ with $a_j$ it passes to the left son if $a_i<a_j$ and to the right son if $a_i\ge a_j$, until a leaf is reached; the output is the label of that leaf.
--
--   A root-to-leaf path is recorded as the sequence of its comparisons with their outcomes ($a_i<a_j$, left, or $a_i\ge a_j$, right). Leaves correspond one-to-one to their root-to-leaf paths, and the **depth** of a leaf is the length of its path. The **depth on input $a$** is the depth of the leaf reached on $a$, i.e. the number of comparisons made. The **height** of the tree is the height of the underlying binary tree (the largest depth of any leaf, reached or not). A root-to-leaf path is **reachable** if it is followed by some input of $n$ distinct elements of some linearly ordered set.
--
--   **Formalization Note.** Indices are $0,\dots,n-1$ (`Fin n`). Inputs are functions $a$ from the indices to an arbitrary linearly ordered type. A vertex may compare an element with itself (the book does not exclude it; such a comparison always branches right). The height is defined through the binary-tree height of `AHU.Sorting.BinTree`.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §1.5 IV (decision trees), pp. 24–25, and §3.3, branching convention, p. 86

import Mathlib
import Definitions.hex_02.hex_37.Def_AHU_Sorting_BinTree

/-!
# Comparison decision trees — AHU §1.5 (pp. 24–25) and §3.3 (p. 86)

Aho, Hopcroft & Ullman (1974), §1.5 IV (p. 24): a *decision tree* is a binary tree; each interior
vertex represents a decision (a test), control passes from the root to one of the sons depending on
the outcome, until a leaf is reached; the desired output is available at the leaf reached.
§3.3 (p. 86): the inputs are `n` elements `a_1, …, a_n` of a linearly ordered set, a vertex compares
two of them, and "if element `a` is compared with element `b` at some vertex `v` of a decision tree,
then we branch to the left son of `v` if `a < b`, and to the right son if `a ≥ b`."

Encoding: inputs are `a : Fin n → α` (0-based indices) for a linearly ordered `α`; an interior
vertex `node i j l r` compares `a i` with `a j`; a leaf carries an output label of type `β`.
A root-to-leaf path is recorded as the list of its comparisons with their outcomes
(`Comparison`): `⟨i, j, true⟩` = "`a i` compared with `a j`, outcome `a i < a j`, branch left",
`⟨i, j, false⟩` = "outcome `a i ≥ a j`, branch right". A leaf is identified with its root-to-leaf
path (`IsLeafPath`), and its depth is the length of that path.
-/

namespace AHU.Sorting

/-- A comparison decision tree on inputs `a_0, …, a_{n-1}` with leaf outputs in `β`: a leaf with an
output, or a vertex comparing `a i` with `a j` with a left son (taken if `a i < a j`) and a right
son (taken if `a i ≥ a j`). -/
inductive DecisionTree (n : ℕ) (β : Type)
  | leaf (out : β)
  | node (i j : Fin n) (left right : DecisionTree n β)

/-- One step of a root-to-leaf path: `a i` was compared with `a j`, and `less = true` iff the
outcome was `a i < a j` (left branch); `less = false` means `a i ≥ a j` (right branch). -/
structure Comparison (n : ℕ) where
  i : Fin n
  j : Fin n
  less : Bool
  deriving DecidableEq

namespace DecisionTree

variable {n : ℕ} {β : Type}

/-- The underlying binary tree (every comparison vertex has a left and a right son). -/
def toBinTree : DecisionTree n β → BinTree
  | leaf _ => .leaf
  | node _ _ l r => .both l.toBinTree r.toBinTree

/-- The height of the decision tree (the height of the underlying binary tree): the length of a
longest root-to-leaf path, reached by an input or not (p. 25, p. 86). -/
def height (T : DecisionTree n β) : ℕ := T.toBinTree.height

/-- The output at the leaf reached on input `a` (branch left iff `a i < a j`). -/
def eval {α : Type} [LinearOrder α] (a : Fin n → α) : DecisionTree n β → β
  | leaf b => b
  | node i j l r => if a i < a j then l.eval a else r.eval a

/-- The root-to-leaf path followed on input `a`, as the list of its comparisons and outcomes. -/
def pathOn {α : Type} [LinearOrder α] (a : Fin n → α) : DecisionTree n β → List (Comparison n)
  | leaf _ => []
  | node i j l r =>
    if a i < a j then ⟨i, j, true⟩ :: l.pathOn a else ⟨i, j, false⟩ :: r.pathOn a

/-- The depth of the leaf reached on input `a` = the number of comparisons made on input `a`. -/
def depthOn {α : Type} [LinearOrder α] (T : DecisionTree n β) (a : Fin n → α) : ℕ :=
  (T.pathOn a).length

/-- `IsLeafPath T p b`: `p` is the sequence of comparisons and outcomes along a path of `T` from
the root to a leaf, and that leaf carries the output `b`. Leaves of `T` correspond one-to-one to
such paths `p`; the depth of the leaf is `p.length`. -/
inductive IsLeafPath : DecisionTree n β → List (Comparison n) → β → Prop
  | leaf (b : β) : IsLeafPath (leaf b) [] b
  | left (i j : Fin n) (l r : DecisionTree n β) (p : List (Comparison n)) (b : β) :
      IsLeafPath l p b → IsLeafPath (node i j l r) (⟨i, j, true⟩ :: p) b
  | right (i j : Fin n) (l r : DecisionTree n β) (p : List (Comparison n)) (b : β) :
      IsLeafPath r p b → IsLeafPath (node i j l r) (⟨i, j, false⟩ :: p) b

/-- The root-to-leaf path `p` of `T` is followed by some input of `n` distinct elements of some
linearly ordered set, i.e. its leaf is reached by some input. -/
def Reachable (T : DecisionTree n β) (p : List (Comparison n)) : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (a : Fin n → α), Function.Injective a ∧ T.pathOn a = p

end DecisionTree

end AHU.Sorting


