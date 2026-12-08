-- Prove2me | Definitions.hex_02.hex_37.Def_AHU_Sorting_BinTree
-- name    : AHU_Sorting_BinTree
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:31.098186+00:00
-- url     : https://prove2.me/theorems/023713e2-35d7-5d09-bc47-2a210d12c2b4
-- title:
--   Binary trees, their height and their number of leaves (§2.4)
-- statement:
--   A **binary tree** is an ordered tree in which each son of a vertex is distinguished either as a left son or as a right son, and no vertex has more than one left son nor more than one right son. Equivalently, a binary tree consists of a root that has no son, only a left son, only a right son, or a left son and a right son, each son being the root of a binary subtree. A **leaf** is a vertex with no sons, and the **height** of the tree is the length (number of edges) of a longest path from the root to a leaf; a tree consisting of a single vertex has height $0$ and one leaf.
--
--   **Formalization Note.** Trees are nonempty (every tree has a root); the four constructors are the four possible sets of sons of the root.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §2.4, definitions of binary tree and of height, pp. 52–53

import Mathlib

/-!
# Binary trees, their height and their leaves — AHU §2.4, p. 53; used in Lemma 3.1, p. 86

Aho, Hopcroft & Ullman, *The Design and Analysis of Computer Algorithms* (1974), §2.4 (p. 53): a *binary
tree* is an ordered tree in which (1) each son of a vertex is distinguished either as a left son or
as a right son, and (2) no vertex has more than one left son nor more than one right son. The
*height* of a tree is the length of a longest path from the root to a leaf; a *leaf* is a vertex
with no sons.

A binary tree is encoded by its root: a vertex with no son (`leaf`), with only a left son
(`onlyLeft`), with only a right son (`onlyRight`), or with both sons (`both`). Every binary tree
has a root (trees are nonempty).
-/

namespace AHU.Sorting

/-- A (nonempty) binary tree (§2.4): the root has no son, only a left son, only a right son, or a
left and a right son, each the root of a binary subtree. -/
inductive BinTree
  | leaf
  | onlyLeft (l : BinTree)
  | onlyRight (r : BinTree)
  | both (l r : BinTree)

namespace BinTree

/-- The height of a binary tree: the length (number of edges) of a longest path from the root to a
leaf (§2.4). A single vertex has height `0`. -/
def height : BinTree → ℕ
  | leaf => 0
  | onlyLeft l => l.height + 1
  | onlyRight r => r.height + 1
  | both l r => max l.height r.height + 1

/-- The number of leaves (vertices without sons) of a binary tree. -/
def numLeaves : BinTree → ℕ
  | leaf => 1
  | onlyLeft l => l.numLeaves
  | onlyRight r => r.numLeaves
  | both l r => l.numLeaves + r.numLeaves

end BinTree

end AHU.Sorting


