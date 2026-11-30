-- Prove2me | Definitions.hex_0d.hex_09.Def_FoundationsML_MultiClass_BinaryFeatureTree
-- name    : FoundationsML_MultiClass_BinaryFeatureTree
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:48:50.466833+00:00
-- url     : https://prove2.me/theorems/0d09e4ed-d82a-5a10-b67e-476b66cdb870
-- title:
--   Binary decision trees over $N$ binary features and the class $\mathcal H_{N,n}$
-- statement:
--   Binary decision trees over $N$ binary (Boolean) features, as in the decision-tree setting of Mohri, Rostamizadeh and Talwalkar, Section 9.3.3, specialized to categorical binary questions.
--
--   A tree $T$ is either
--   1. a **leaf** carrying a label $b\in\{0,1\}$, or
--   2. an **internal node** that asks the question "is $x_i=1$?" for a feature $i\in\{1,\dots,N\}$. It has a left subtree, followed when the answer is no, and a right subtree, followed when the answer is yes.
--
--   The tree defines a classifier $h_T:\{0,1\}^N\to\{0,1\}$ by routing $x$ from the root to a leaf and outputting that leaf's label. The **size** $|T|$ is the total number of nodes, internal nodes and leaves together.
--
--   For $n\in\mathbb N$, the hypothesis set of decision trees with at most $n$ nodes is
--   $$\mathcal H_{N,n}=\{h_T: |T|\le n\}.$$
--
--   **Formalization Note.** `BinFeatureTree N` is the inductive type of such trees, `eval` is $h_T$, `size` is $|T|$, and `binTreeClass N n` is $\mathcal H_{N,n}$ as a set of functions `(Fin N → Bool) → Bool`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 9.3.3 (decision trees), pp. 224-227, and Exercise 9.5, p. 237

import Mathlib

namespace FoundationsML.MultiClass

/-- A binary decision tree over `N` binary features with binary leaf labels: a leaf carries a
label in `Bool`, and an internal node queries feature `i` and continues to the left subtree
when `x i = false` and to the right subtree when `x i = true`. -/
inductive BinFeatureTree (N : ℕ) : Type
  | leaf (b : Bool) : BinFeatureTree N
  | node (i : Fin N) (l r : BinFeatureTree N) : BinFeatureTree N
  deriving DecidableEq

namespace BinFeatureTree

/-- The classifier computed by the tree. -/
def eval {N : ℕ} : BinFeatureTree N → (Fin N → Bool) → Bool
  | leaf b, _ => b
  | node i l r, x => if x i then eval r x else eval l x

/-- Number of nodes (internal nodes and leaves). -/
def size {N : ℕ} : BinFeatureTree N → ℕ
  | leaf _ => 1
  | node _ l r => size l + size r + 1

end BinFeatureTree

/-- The hypothesis set of binary decision trees with at most `n` nodes over `N` binary
features. -/
def binTreeClass (N n : ℕ) : Set ((Fin N → Bool) → Bool) :=
  {h | ∃ T : BinFeatureTree N, T.size ≤ n ∧ h = T.eval}

end FoundationsML.MultiClass


