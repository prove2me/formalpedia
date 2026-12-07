-- Prove2me | Definitions.hex_fe.hex_e5.Def_SimplifiedQWR_Trees
-- name    : SimplifiedQWR_Trees
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:54.894601+00:00
-- url     : https://prove2.me/theorems/fee50edc-0f31-572f-883c-ae0d42ff8446
-- title:
--   Binary-label trees, local leaf swaps and effective trees
-- statement:
--   A tree is given by its **binary representation** (Definition 3.3): an injective labelling of its leaves by binary strings of a common length $\ell$ (`false` = left child, `true` = right child); its nodes are the prefixes of the labels. The **local leaf swap at the node $s$** with $|s|=k$ (Definition 3.4, Figure 6) replaces every label $s\,b_{k+1}b_{k+2}\,t$ by $s\,b_{k+2}b_{k+1}\,t$. The **effective tree** contracts every chain of internal nodes that have a unique child; it is a full binary plane tree whose leaves are the leaves of the original tree. The module also defines the elementary operations on effective trees: swapping the two children of a node and the two tree rotations at a node (Figure 8), each addressed by the path from the root.
--
--   These objects are used in the cone construction of Lemma 3.2.
--
--   **Formalization Note** All labels have the same length, as for the labels $\ell_t(e)$ of Definition 3.5.
-- source:
--   Hsieh, Li, Lin, Simplified Quantum Weight Reduction with Optimal Bounds, arXiv:2510.09601v2, Definitions 3.3-3.4 p. 16, effective tree p. 17, Figures 6-8 pp. 16-18

import Mathlib

/-!
Binary-label trees, local leaf swaps and effective trees (Hsieh, Li, Lin, arXiv:2510.09601v2,
Definitions 3.3–3.4 and the paragraph before Claim 3.6, pp. 16–17; Figures 6, 8).

A tree is given by its binary representation (Definition 3.3): an injective labelling of its
leaves `i : ι` by binary strings `lab i ∈ {0,1}^ℓ` (`false` = left child, `true` = right child);
its nodes are the prefixes of the labels. A local leaf swap at the node `s` with `|s| = k`
(Definition 3.4) exchanges the coordinates `k+1` and `k+2` (`0`-based: `k` and `k+1`) of every
label with prefix `s`. The effective tree contracts every chain of internal nodes with a unique
child; it is a full binary plane tree with leaves in `ι`.
-/

namespace SimplifiedQWR

open scoped Classical

/-- Full binary plane trees with leaves labelled by `ι`. -/
inductive PTree (ι : Type) where
  | leaf : ι → PTree ι
  | node : PTree ι → PTree ι → PTree ι
  deriving DecidableEq

namespace PTree

variable {ι : Type}

/-- Swap the two children of the root (fails on a leaf). -/
def swapRoot : PTree ι → Option (PTree ι)
  | node l r => some (node r l)
  | leaf _ => none

/-- Tree rotation at the root (Figure 8): `(a, (b, c)) ↦ ((a, b), c)`. -/
def rotLeft : PTree ι → Option (PTree ι)
  | node a (node b c) => some (node (node a b) c)
  | _ => none

/-- Tree rotation at the root (Figure 8): `((a, b), c) ↦ (a, (b, c))`. -/
def rotRight : PTree ι → Option (PTree ι)
  | node (node a b) c => some (node a (node b c))
  | _ => none

/-- Apply a partial operation at the node reached by the path `p` (`false` = left). -/
def atPath (f : PTree ι → Option (PTree ι)) : List Bool → PTree ι → Option (PTree ι)
  | [], t => f t
  | b :: p, node l r =>
      if b then (atPath f p r).map (fun r' => node l r')
      else (atPath f p l).map (fun l' => node l' r)
  | _ :: _, leaf _ => none

end PTree

/-- An elementary operation on an effective tree: swap of the two children of a node, or a tree
rotation at a node, the node given by its path from the root. -/
inductive TreeOp where
  | swap : List Bool → TreeOp
  | rotL : List Bool → TreeOp
  | rotR : List Bool → TreeOp

namespace TreeOp

/-- Apply an elementary operation. -/
def apply {ι : Type} : TreeOp → PTree ι → Option (PTree ι)
  | swap p => PTree.atPath PTree.swapRoot p
  | rotL p => PTree.atPath PTree.rotLeft p
  | rotR p => PTree.atPath PTree.rotRight p

/-- Apply a list of elementary operations in order. -/
def applyList {ι : Type} : List TreeOp → PTree ι → Option (PTree ι)
  | [], t => some t
  | o :: os, t => (o.apply t).bind (applyList os)

end TreeOp

section Labels

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- Bit `d` of a label (`false` beyond the length). -/
def bitAt (w : Fin ℓ → Bool) (d : ℕ) : Bool := if h : d < ℓ then w ⟨d, h⟩ else false

/-- The label `w` has the prefix `s`. -/
def HasPrefix (w : Fin ℓ → Bool) (s : List Bool) : Prop :=
  s.length ≤ ℓ ∧ ∀ i (hi : i < s.length), bitAt w i = s[i]

/-- `s` is a node of the tree with leaf labels `lab`: some leaf label has prefix `s`. -/
def IsNode (lab : ι → Fin ℓ → Bool) (s : List Bool) : Prop := ∃ i, HasPrefix (lab i) s

/-- The local leaf swap at the node `s` (Definition 3.4): for every label with prefix `s`, the
two coordinates following `s` are exchanged. -/
noncomputable def localSwap (lab : ι → Fin ℓ → Bool) (s : List Bool) : ι → Fin ℓ → Bool := fun i =>
  if HasPrefix (lab i) s then
    fun c => bitAt (lab i) (if c.val = s.length then s.length + 1
      else if c.val = s.length + 1 then s.length else c.val)
  else lab i

/-- The effective tree of the leaves `S` (all sharing a common prefix of length `d`) built from
depth `d` on, with fuel `fuel`: internal nodes with a unique child are contracted. -/
noncomputable def effAux (lab : ι → Fin ℓ → Bool) : ℕ → Finset ι → ℕ → Option (PTree ι)
  | 0, S, _ => if h : ∃ i, S = {i} then some (PTree.leaf h.choose) else none
  | fuel + 1, S, d =>
      if h : ∃ i, S = {i} then some (PTree.leaf h.choose)
      else
        let L := S.filter (fun i => bitAt (lab i) d = false)
        let R := S.filter (fun i => bitAt (lab i) d = true)
        match effAux lab fuel L (d + 1), effAux lab fuel R (d + 1) with
        | some a, some b => some (PTree.node a b)
        | some a, none => some a
        | none, some b => some b
        | none, none => none

/-- The effective tree of the subtree rooted at the node `s` (`none` if `s` is not a node). -/
noncomputable def effSub (lab : ι → Fin ℓ → Bool) (s : List Bool) : Option (PTree ι) :=
  effAux lab (ℓ - s.length) (Finset.univ.filter (fun i => HasPrefix (lab i) s)) s.length

/-- The effective tree of the whole tree (`none` for the empty tree). -/
noncomputable def effTree (lab : ι → Fin ℓ → Bool) : Option (PTree ι) := effSub lab []

end Labels

end SimplifiedQWR


