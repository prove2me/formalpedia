-- Prove2me | Definitions.hex_a3.hex_ec.Def_ZSZLPCodes_TannerGraph
-- name    : ZSZLPCodes_TannerGraph
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:41.417722+00:00
-- url     : https://prove2.me/theorems/a3ec8816-12f5-5cf7-872f-00408dba117e
-- title:
--   Tanner graph of a binary matrix and its girth (Definition C.4)
-- statement:
--   For a binary matrix $H\in\mathbb F_2^{|C|\times|V|}$ the **Tanner graph** is the simple bipartite graph on the variable nodes $V$ (columns) and check nodes $C$ (rows), with an edge $v-c$ iff $H_{cv}=1$. Its **girth** (Definition C.4) is the length of a shortest cycle, $\infty$ when the graph is acyclic.
--
--   **Formalization Note** The paper defines the girth as $\min_{z\in\ker\partial_{ve}\setminus\{0\}}|z|$ over the cycle space; a nonzero element of the cycle space contains a cycle and every cycle is such an element of weight equal to its length, so this is Mathlib's `SimpleGraph.egirth` of the Tanner graph.
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Definition C.4, p. 53

import Mathlib

namespace ZSZLPCodes

/-!
# Tanner graph and girth (Definition C.4)

arXiv:2607.27644v1, Definition C.4 (p. 53).

The Tanner graph of `H ∈ F₂^{|C|×|V|}` is the simple bipartite graph on `V ⊕ C` (columns, then rows)
with `v ~ c` iff `H_{c v} = 1`. Its girth is Mathlib's `SimpleGraph.egirth`: the length of a
shortest cycle, `⊤ = ∞` when the graph is acyclic. This equals the paper's
`min_{z ∈ ker ∂_ve \ {0}} |z|`: a nonzero cycle-space element contains a cycle, and a cycle is a
cycle-space element of weight equal to its length.
-/

variable {m n : Type*}

/-- The adjacency relation of the Tanner graph, oriented from a variable node to a check node. -/
def tannerRel (H : Matrix m n (ZMod 2)) : n ⊕ m → n ⊕ m → Prop
  | .inl v, .inr c => H c v = 1
  | _, _ => False

/-- The Tanner graph of `H` (Definition C.4): vertices `V ⊕ C`, an edge `v — c` iff `H_{c v} = 1`. -/
def tannerGraph (H : Matrix m n (ZMod 2)) : SimpleGraph (n ⊕ m) :=
  SimpleGraph.fromRel (tannerRel H)

/-- `girth(H)` of Definition C.4: the girth of the Tanner graph of `H`, `⊤` if acyclic. -/
noncomputable def girth (H : Matrix m n (ZMod 2)) : ℕ∞ := (tannerGraph H).egirth

end ZSZLPCodes


