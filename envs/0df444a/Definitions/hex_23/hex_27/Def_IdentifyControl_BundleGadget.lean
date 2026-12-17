-- Prove2me | Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget
-- name    : IdentifyControl_BundleGadget
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T19:04:14.22452+00:00
-- url     : https://prove2.me/theorems/2327b36d-4847-534a-8b93-f63054339f4b
-- title:
--   Bundle gadget $B_e$ of the proof of Theorem 4.11
-- statement:
--   The **bundle gadget** of the proof of Theorem 4.11 turns an instance $(D, s, t, \bar E, k)$ of the identifying-set completion problem of Theorem C.4 into an instance $(D', s, t, k')$ of the identifying-set problem of Theorem 4.11.
--
--   Let $D = (V, E)$ be a digraph with $V = \{0, \dots, n-1\}$ and arcs $e_0, \dots, e_{m-1}$, let $s, t \in V$, $\bar E \subseteq E$ and $k \in \mathbb N$. Every arc $e = (u, v) \in \bar E$ is removed and replaced by two new nodes $u_e, v_e$ together with the five arcs
--
--   $$
--   B_e = \{(u, u_e),\ (u, v_e),\ (u_e, v_e),\ (u_e, v),\ (v_e, v)\}.
--   $$
--
--   Arcs not in $\bar E$ are kept. The terminals stay $s$ and $t$, and the budget becomes
--
--   $$
--   k' = k + 2|\bar E|.
--   $$
--
--   The construction is used to show that the problem of Theorem C.4 reduces to the problem of Theorem 4.11 (Claims C.9 and C.10): every identifying set of $D'$ must contain two arcs of each gadget $B_e$, and these two arcs play the role of the arc $e$ in the prescribed set $\bar E$.
--
--   **Formalization Note** Nodes of $D$ keep their numbers; arc $e_j$ owns the new nodes $u_j = n + 2j$ and $v_j = n + 2j + 1$ and the five arcs numbered $5j, \dots, 5j+4$. For $e_j \in \bar E$ these are the arcs of $B_{e_j}$ in the order above; for $e_j \notin \bar E$ arc $5j$ is a copy of $e_j$ and arcs $5j+1, \dots, 5j+4$ are loops at the isolated node $u_j$. Such loops lie on no path, so they change neither the set of $s$-$t$-paths nor the identifying sets.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem 4.11, p. 27 (PDF 28): the gadget B_e and the budget k' = k + 2|Ē|

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding

set_option autoImplicit false

namespace IdentifyControl

/-!
# The bundle gadget of the proof of Theorem 4.11

Proof of Theorem 4.11 (Klimm and Matuschke, arXiv:2602.16311v1, Appendix C, p. 27 (PDF 28)): an
instance `(D, s, t, Ē, k)` of the problem of Theorem C.4 is turned into an instance
`(D', s, t, k + 2|Ē|)` of the problem of Theorem 4.11 by replacing every arc `e = (u, v) ∈ Ē` by two
new nodes `u_e, v_e` and the arc set
`B_e = {(u, u_e), (u, v_e), (u_e, v_e), (u_e, v), (v_e, v)}`.

Layout of `D'`: the nodes of `D` keep their numbers `0, …, n − 1`; arc number `j` of `D` owns the
two new nodes `u_j = n + 2j` and `v_j = n + 2j + 1`, and the five arcs number `5j, …, 5j + 4`. For
`j ∈ Ē` these are the five arcs of `B_j` (in the order above); for `j ∉ Ē` arc `5j` is a copy of
arc `j` and arcs `5j + 1, …, 5j + 4` are loops at the isolated node `u_j`, which lie on no path.
-/

/-- Arc number `5j + r` of the bundle-gadget digraph, as a (tail, head) pair. -/
def bundleArc (G : DigraphInst) (Ebar : Finset (Fin G.arcs.length)) (j : Fin G.arcs.length)
    (r : Fin 5) : Fin (G.n + 2 * G.arcs.length) × Fin (G.n + 2 * G.arcs.length) :=
  let a : Fin (G.n + 2 * G.arcs.length) := Fin.castAdd _ (G.arcs.get j).1
  let b : Fin (G.n + 2 * G.arcs.length) := Fin.castAdd _ (G.arcs.get j).2
  let u : Fin (G.n + 2 * G.arcs.length) := ⟨G.n + 2 * j.val, by have := j.isLt; omega⟩
  let w : Fin (G.n + 2 * G.arcs.length) := ⟨G.n + 2 * j.val + 1, by have := j.isLt; omega⟩
  if j ∈ Ebar then ![(a, u), (a, w), (u, w), (u, b), (w, b)] r
  else if r = 0 then (a, b) else (u, u)

/-- The digraph `D'` of the bundle-gadget construction. -/
def bundleDigraph (G : DigraphInst) (Ebar : Finset (Fin G.arcs.length)) : DigraphInst :=
  ⟨G.n + 2 * G.arcs.length,
    List.ofFn fun i : Fin (G.arcs.length * 5) =>
      bundleArc G Ebar (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2⟩

/-- The instance `(D', s, t, k + 2|Ē|)` of Theorem 4.11 built from an instance `(D, s, t, Ē, k)` of
Theorem C.4. -/
def bundleInst (I : CompletionInst) : BudgetInst where
  G := bundleDigraph I.G I.Ebar
  s := Fin.castAdd _ I.s
  t := Fin.castAdd _ I.t
  k := I.k + 2 * I.Ebar.card

end IdentifyControl


