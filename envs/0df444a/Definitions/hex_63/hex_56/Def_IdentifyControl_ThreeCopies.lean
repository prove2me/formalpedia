-- Prove2me | Definitions.hex_63.hex_56.Def_IdentifyControl_ThreeCopies
-- name    : IdentifyControl_ThreeCopies
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:26.048269+00:00
-- url     : https://prove2.me/theorems/6356d786-085f-5d75-a048-17758a349e6e
-- title:
--   Three-copy digraph $D'$ of the proof of Theorem C.2
-- statement:
--   The **three-copy digraph** $D'$ in the proof of Theorem C.2 turns an instance of Forbidden Pairs $s$-$t$ Path Interdiction into an instance of the forbidden-pairs identification problem in which every forbidden pair meets the prescribed arc set $\bar E$.
--
--   Let $D = (V, E)$ be a digraph with nodes $s \neq t$ and let $\mathcal F$ be a family of forbidden arc pairs. Take three copies $D_0, D_1, D_2$ of $D$, writing $v_c$ and $e_c$ for the copies of a node $v$ and an arc $e$ in $D_c$, and identify
--   $$
--   s_0 = s_1, \qquad t_0 = t_1 = s_2 .
--   $$
--   The resulting digraph $D'$ has source $s' := s_0$ and sink $t' := t_2$. Its forbidden pairs $\mathcal F'$ are
--
--   1. $\{e_2, e'_2\}$ for every pair $\{e, e'\} \in \mathcal F$, and
--   2. $\{e_0, e'_2\}$ and $\{e_1, e'_2\}$ for all distinct arcs $e \neq e'$ of $D$ with a common tail.
--
--   The prescribed arc set is $\bar E := E_2$, the arcs of the third copy, so every pair of $\mathcal F'$ meets $\bar E$.
--
--   An $s'$-$t'$-path of $D'$ runs through $D_0$ or $D_1$ and then through $D_2$; the pairs of the second kind force both halves to be copies of the same valid path of $D$. This is how the construction converts "hitting every valid path" into "distinguishing the two copies $P_0, P_1$ of every valid path".
--
--   **Formalization Note** Nodes of $D'$ are pairs `(c, v) : Fin 3 × V` and arcs are pairs `(c, e) : Fin 3 × E`. The map `nu s t c v` sends the copy $v_c$ to its representative: $s_0 = s_1$ is `(0, s)` and $t_0 = t_1 = s_2$ is `(2, s)`; unused pairs such as `(1, s)` are isolated nodes. Forbidden pairs are given by a list `L` of ordered arc pairs (`FpL L` is the family $\{\{x, y\} : (x, y) \in L\}$); `L2 D allE L` lists $\mathcal F'$, where `allE` lists the arcs of $D$, and `Eb2` is $E_2$.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem C.2, pp. 22-23 (PDF 23-24), Fig. 3

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph

set_option autoImplicit false

/-!
# The three-copy construction of Theorem C.2

Klimm and Matuschke, *When to Identify Is to Control*, arXiv:2602.16311v1, Appendix C, proof of
Theorem C.2, pp. 22–23 (PDF 23–24), Fig. 3. Given a digraph `D = (V, E)` with nodes `s, t` and a
list `L` of forbidden pairs, the digraph `D'` consists of three copies `D₀, D₁, D₂` of `D` (nodes
`(c, v)`, arcs `(c, e)` for `c ∈ {0, 1, 2}`) with the identifications `s₀ = s₁` and
`t₀ = t₁ = s₂`; its source is `s' = s₀` and its sink `t' = t₂`. The forbidden pairs of `D'` are
`{e₂, e'₂}` for every pair `{e, e'}` of `D`, and `{e₀, e'₂}`, `{e₁, e'₂}` for all distinct arcs
`e ≠ e'` of `D` with a common tail. The special arc set is `Ē := E₂`.
-/

namespace IdentifyControl

namespace ThreeCopies

/-- The family of forbidden pairs `{{x, y} : (x, y) ∈ L}` given by a list `L` of arc pairs. -/
def FpL {X : Type} [DecidableEq X] (L : List (X × X)) : Set (Finset X) :=
  {f | ∃ p ∈ L, f = {p.1, p.2}}

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- The node of `D'` that represents the copy `v_c` of `v`: copy `2` is `(2, v)`; `t₀ = t₁ = s₂`
is `(2, s)`; `s₀ = s₁` is `(0, s)`; all other nodes of copies `0` and `1` are `(c, v)`. -/
def nu (s t : V) (c : Fin 3) (v : V) : Fin 3 × V :=
  if c = 2 then (2, v)
  else if c = 0 then (if v = t then (2, s) else (0, v))
  else (if v = s then (0, s) else if v = t then (2, s) else (1, v))

/-- The digraph `D'`: the arc `(c, e)` runs from the copy `c` of the tail of `e` to the copy `c` of
its head. -/
def D2 (D : Digraph V E) (s t : V) : Digraph (Fin 3 × V) (Fin 3 × E) :=
  ⟨fun x => nu s t x.1 (D.tail x.2), fun x => nu s t x.1 (D.head x.2)⟩

/-- The forbidden pairs of `D'` as a list: `((2, e), (2, e'))` for every `(e, e') ∈ L`, and
`((0, e), (2, e'))`, `((1, e), (2, e'))` for every pair of distinct arcs `e ≠ e'` of `D` with a
common tail (`allE` lists the arcs of `D`). -/
def L2 (D : Digraph V E) (allE : List E) (L : List (E × E)) : List ((Fin 3 × E) × (Fin 3 × E)) :=
  L.map (fun p => ((2, p.1), (2, p.2))) ++
    ((allE.flatMap (fun e => allE.map (fun e' => (e, e')))).filter
      (fun p => decide (p.1 ≠ p.2 ∧ D.tail p.1 = D.tail p.2))).flatMap
      (fun p => [((0, p.1), (2, p.2)), ((1, p.1), (2, p.2))])

/-- `Ē := E₂`, the arcs of the third copy. -/
def Eb2 [Fintype E] : Finset (Fin 3 × E) := Finset.univ.filter (fun x => x.1 = 2)

end ThreeCopies

end IdentifyControl


