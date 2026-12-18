-- Prove2me | Definitions.hex_85.hex_03.Def_IdentifyControl_Subdivide
-- name    : IdentifyControl_Subdivide
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T20:48:03.275194+00:00
-- url     : https://prove2.me/theorems/8503012f-1103-58e2-b5c9-4181a677113c
-- title:
--   Arc subdivision making forbidden pairs disjoint (proof of Theorem C.4)
-- statement:
--   The **subdivided digraph** used in the proof of Theorem C.4 to make the forbidden pairs pairwise disjoint.
--
--   Let $D = (V, E)$ be a digraph and $n \in \mathbb N$. The subdivided digraph $D^{(n)}$ replaces every arc $e = (v, w)$ by a directed path of $n + 1$ pieces
--   $$
--   v \xrightarrow{(e,0)} (e,0) \xrightarrow{(e,1)} (e,1) \longrightarrow \cdots \longrightarrow (e,n-1) \xrightarrow{(e,n)} w
--   $$
--   through $n$ new nodes $(e, 0), \dots, (e, n-1)$. Thus the nodes of $D^{(n)}$ are $V$ together with these new nodes, and its arcs are the pairs $(e, i)$ with $e \in E$ and $0 \le i \le n$.
--
--   Given $r$ forbidden pairs $(x_1, y_1), \dots, (x_r, y_r)$ of arcs of $D$, take $n = 2r$ and move the $j$-th pair ($j = 0, \dots, r-1$) to the pieces
--   $$
--   a_j = (x_j, 2j + 1), \qquad b_j = (y_j, 2j + 2).
--   $$
--   The $2r$ arcs $a_j, b_j$ are pairwise distinct even if an arc of $D$ occurs in several pairs. The prescribed arc set $\bar E$ of $D$ becomes the set of all pieces of arcs of $\bar E$.
--
--   Paths of $D^{(n)}$ between original nodes are exactly the subdivisions of paths of $D$, so subdividing changes neither the valid paths nor the identification problem. This realizes the source's remark "we can ensure this property by subdividing edges that appear in multiple pairs".
--
--   **Formalization Note** The nodes are `V ⊕ (E × Fin n)` and the arcs are `E × Fin (n + 1)`. The pairs are given by a list `L`, `pa1 L j` and `pa2 L j` are $a_j$ and $b_j$, and `EbSub Ebar` is the subdivided $\bar E$.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem C.4, p. 24 (PDF 25): 'we can ensure this property by subdividing edges that appear in multiple pairs of F'

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph

set_option autoImplicit false

/-!
# Subdividing arcs to make forbidden pairs disjoint

Klimm and Matuschke, *When to Identify Is to Control*, arXiv:2602.16311v1, Appendix C, proof of
Theorem C.4, p. 24 (PDF 25): "we can assume that `F ∩ F' = ∅` for `F, F' ∈ 𝓕` (we can ensure this
property by subdividing edges that appear in multiple pairs of `𝓕`)". Every arc `e` of
`D = (V, E)` is replaced by a path of `n + 1` pieces `(e, 0), …, (e, n)` through `n` new nodes
`(e, 0), …, (e, n - 1)`. With `n = 2r` for `r` forbidden pairs `(x_j, y_j)`, the `j`-th pair is
moved to the pieces `(x_j, 2j + 1)` and `(y_j, 2j + 2)`, so different pairs use different arcs.
-/

namespace IdentifyControl

namespace Subdivide

variable {V E : Type}

/-- The subdivided digraph: arcs `(e, i)` for `i ≤ n`; the piece `(e, i)` runs from `tail e`
(if `i = 0`) or the new node `(e, i - 1)` to the new node `(e, i)` (if `i < n`) or `head e`. -/
def Dsub (D : Digraph V E) (n : ℕ) : Digraph (V ⊕ (E × Fin n)) (E × Fin (n + 1)) :=
  ⟨fun x => if h : x.2.val = 0 then .inl (D.tail x.1) else .inr (x.1, ⟨x.2.val - 1, by omega⟩),
   fun x => if h : x.2.val < n then .inr (x.1, ⟨x.2.val, h⟩) else .inl (D.head x.1)⟩

/-- The first arc `(x_j, 2j + 1)` of the `j`-th subdivided pair, for a list `L` of `r` pairs. -/
def pa1 (L : List (E × E)) (j : Fin L.length) : E × Fin (2 * L.length + 1) :=
  ((L.get j).1, ⟨2 * j.val + 1, by omega⟩)

/-- The second arc `(y_j, 2j + 2)` of the `j`-th subdivided pair. -/
def pa2 (L : List (E × E)) (j : Fin L.length) : E × Fin (2 * L.length + 1) :=
  ((L.get j).2, ⟨2 * j.val + 2, by omega⟩)

/-- The prescribed arcs of the subdivided digraph: all pieces of arcs in `Ē`. -/
def EbSub [Fintype E] [DecidableEq E] {n : ℕ} (Ebar : Finset E) : Finset (E × Fin (n + 1)) :=
  Finset.univ.filter (fun x => x.1 ∈ Ebar)

end Subdivide

end IdentifyControl


