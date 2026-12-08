-- Prove2me | Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead
-- name    : WeldedTreeLB_CoreRead
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:20.559067+00:00
-- url     : https://prove2.me/theorems/90210b9e-4ebc-5866-a244-e69f7bbe45ee
-- title:
--   The core forest read from a database, the core C(A,B) as an abstract forest, P_top, and forest isomorphism
-- statement:
--   Appendix A.1 (p. 30).
--
--   - The graph of a database: ordinary tree edges between vertices in the blocks (depth $\ge n/2$) and the stored weld edges, with their colors. Terminals: block vertices with a label and stored weld endpoints. The core read from the database: the vertices on paths between terminals (the smallest subtrees containing them).
--   - Abstract marked, edge-colored forests and their isomorphisms (bijections preserving colored adjacency and marks; positions, rooting and weld-ness are forgotten).
--   - The forest read from a database, and $C(A,B)$ of Definition 3.14 as an abstract forest (rooted prefixes of the core components, one-letter extensions colored by the letter, marks at the words of $A$, $B$).
--   - $P_{\mathrm{top}}(D)$, the labels above the blocks; core components and core leaves.
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Appendix A.1, p. 30; Definition 3.14, p. 17

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord

/-!
# Reading the core forest from a database

Section A.1 of arXiv:2609.26712v1 (p. 30) and Definition 3.14 (p. 17): the abstract marked,
edge-colored core forest read from a database, the forest `C(A, B)` of a description, and their
isomorphism (forgetting embedded positions, rooting and which edges are welds).
-/

namespace WeldedTreeLB

variable {n : ℕ}

/-- A vertex lies in the blocks: depth at least `n/2` (Definition 3.10). -/
def InBlocks (v : Vert n) : Prop := n / 2 ≤ v.depth

/-- An edge of color `c` between `u` and `v` in the graph formed by the ordinary edges inside blocks
and the stored weld edges of the database (p. 30). -/
def DbAdj (D : WDb n) (c : Color) (u v : Vert n) : Prop :=
  InBlocks u ∧ InBlocks v ∧ nbr D.2 c u = some v

/-- The (uncolored) graph of ordinary in-block edges and stored welds. -/
def dbGraph (D : WDb n) : SimpleGraph (Vert n) :=
  SimpleGraph.fromRel fun u v => ∃ c, DbAdj D c u v

/-- `v` is an endpoint of a stored weld of color `c`. -/
def WeldStored (D : WDb n) (c : Color) (v : Vert n) : Prop :=
  ∃ s a, weldPort v c = some (s, a) ∧ (if s then (D.2 c).symm a else D.2 c a) ≠ none

/-- Terminals: block vertices with a recorded label, and stored weld endpoints (p. 30). -/
def Terminal (D : WDb n) (v : Vert n) : Prop :=
  InBlocks v ∧ (D.1 v ≠ none ∨ ∃ c, WeldStored D c v)

/-- The core read from the database: the vertices of the smallest subtrees containing the recorded
labels and stored weld endpoints, i.e. the vertices on paths between terminals (p. 30). -/
def CoreVert (D : WDb n) (v : Vert n) : Prop :=
  ∃ t₁ t₂, Terminal D t₁ ∧ Terminal D t₂ ∧ ∃ p : (dbGraph D).Walk t₁ t₂, p.IsPath ∧ v ∈ p.support

/-- An abstract marked, edge-colored forest on vertices of type `V`: a vertex set, a colored
adjacency and marks (labels). -/
structure AbsForest (n : ℕ) (V : Type) where
  /-- The vertices. -/
  vert : Set V
  /-- Colored adjacency. -/
  adj : Color → V → V → Prop
  /-- Marks (labels) of the vertices. -/
  mark : V → Option (Lbl n)

/-- Isomorphism of abstract forests: a bijection of the vertex sets preserving colored adjacency
and marks. It forgets embedded positions, rooting and which edges are welds (p. 30). -/
def AbsForest.Iso {V V' : Type} (F : AbsForest n V) (G : AbsForest n V') : Prop :=
  ∃ e : F.vert ≃ G.vert, (∀ c (u v : F.vert), F.adj c u v ↔ G.adj c (e u) (e v)) ∧
    ∀ u : F.vert, F.mark u = G.mark (e u)

/-- The abstract core forest read from a database. -/
def dbForest (D : WDb n) : AbsForest n (Vert n) where
  vert := {v | CoreVert D v}
  adj := fun c u v => DbAdj D c u v
  mark := fun v => D.1 v

open Classical in
/-- The vertices of the core components of one side of a description (Definition 3.14): for each
indexing prefix `p`, the prefixes `u ∈ cl(A_p)` extending `a_p`. -/
def sideCoreVerts (n : ℕ) (S : Finset (List Color)) : Set (List Color) :=
  {u | ∃ p ∈ blockPrefixes n S, u ∈ closure (groupOf n S p) ∧ anchorLen n (groupOf n S p) ≤ u.length}

/-- The core `C(A, B)` of a description as an abstract forest (Definition 3.14): vertices are rooted
prefixes `(ρ, u)` of the core components, edges are one-letter extensions colored by the letter, and
the marked vertices are the words of `A` and `B` with their labels. -/
noncomputable def cwForest (d : Desc n) : AbsForest n (Bool × List Color) where
  vert := {x | (x.1 = false ∧ x.2 ∈ sideCoreVerts n d.A) ∨ (x.1 = true ∧ x.2 ∈ sideCoreVerts n d.B)}
  adj := fun c x y => x.1 = y.1 ∧ (y.2 = x.2 ++ [c] ∨ x.2 = y.2 ++ [c])
  mark := fun x => by
    classical
    exact if x ∈ d.rooted then some (d.lab x) else none

/-- The top labeling `P_top(D)`: the restriction of `P` to the vertices above the blocks (p. 30). -/
def ptop (D : WDb n) (v : Vert n) : Option (Lbl n) :=
  if v.depth < n / 2 then D.1 v else none

/-- Two core vertices lie in the same core component. -/
def SameCoreComp (D : WDb n) (u v : Vert n) : Prop :=
  ∃ p : (dbGraph D).Walk u v, ∀ x ∈ p.support, CoreVert D x

/-- `z` is a leaf of the core: exactly one core vertex is adjacent to it. -/
def IsCoreLeaf (D : WDb n) (z : Vert n) : Prop :=
  CoreVert D z ∧ ∃! v, CoreVert D v ∧ (dbGraph D).Adj z v

end WeldedTreeLB


