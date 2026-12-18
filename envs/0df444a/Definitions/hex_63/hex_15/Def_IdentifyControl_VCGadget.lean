-- Prove2me | Definitions.hex_63.hex_15.Def_IdentifyControl_VCGadget
-- name    : IdentifyControl_VCGadget
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:50.084618+00:00
-- url     : https://prove2.me/theorems/63154b06-32c6-5b61-b935-acc565c62d25
-- title:
--   The vertex-cover gadget digraph of Theorem 4.4
-- statement:
--   The digraph built from a Vertex Cover instance in the proof of Theorem 4.4.
--
--   Let $\bar G = (\bar V, \bar E)$ be an undirected graph with vertex set $\bar V = \{0, \dots, p-1\}$ and edges $e \in \{0, \dots, q-1\}$, where edge $e$ joins its two ends $(\mathrm{ends}\,e)_1$ and $(\mathrm{ends}\,e)_2$. Let $\ell \in \mathbb N$ be the number of copies. The digraph $G = (V, E)$ has node set
--
--   $$
--   V = \{s, t\} \cup \{u_e : e \in \bar E\} \cup \{v_i : v \in \bar V,\ i \in [\ell]\}
--   $$
--
--   and arc set $E = E_s \cup E' \cup E_1 \cup \dots \cup E_\ell$, where
--
--   1. $E_s = \{(s, u_e) : e \in \bar E\}$,
--   2. $E' = \{(u_e, v_i) : e \in \bar E,\ v \in e,\ i \in [\ell]\}$,
--   3. $E_i = \{(v_i, t) : v \in \bar V\}$ for $i \in [\ell]$.
--
--   Every $s$-$t$-path of $G$ has the form $s \to u_e \to v_i \to t$ with $v$ an end of $e$, so identifying sets for $X^{\mathrm{path}}_{G,s,t}$ are tied to vertex covers of $\bar G$. The definition also names the predicate "$S$ contains no arc of $E'$".
--
--   **Formalization Note** Nodes are `Bool ⊕ Fin q ⊕ (Fin p × Fin ℓ)` (with $s$ = `inl false`, $t$ = `inl true`) and arcs are `Fin q ⊕ (Fin q × Bool × Fin ℓ) ⊕ (Fin p × Fin ℓ)`. An arc of $E'$ records its edge $e$, a Boolean choosing the end of $e$, and the copy $i$, so parallel edges of $\bar G$ are allowed.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.4, p. 11 (PDF 12), construction of G = (V, E) and Fig. 1

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph

set_option autoImplicit false

/-!
# The vertex-cover gadget of the proof of Theorem 4.4

arXiv:2602.16311v1, proof of Theorem 4.4, p. 11 (PDF 12). An undirected graph `Ḡ` has vertices
`Fin p` and edges `Fin q`, edge `e` joining `(ends e).1` and `(ends e).2`. The digraph `G` has nodes
`s, t`, a node `u_e` per edge and nodes `v_i` per vertex `v` and copy `i ∈ [ℓ]`, and arcs
`E_s = {(s, u_e)}`, `E' = {(u_e, v_i) : v ∈ e}` and `E_i = {(v_i, t)}`.
-/

namespace IdentifyControl.VCG

/-- Nodes: `Sum.inl false = s`, `Sum.inl true = t`, `Sum.inr (Sum.inl e) = u_e`,
`Sum.inr (Sum.inr (v, i)) = v_i`. -/
abbrev Node (p q l : ℕ) : Type := Bool ⊕ Fin q ⊕ (Fin p × Fin l)

/-- Arcs: `Sum.inl e = (s, u_e)`, `Sum.inr (Sum.inl (e, b, i)) = (u_e, v_i)` for the end `v` of `e`
selected by `b`, `Sum.inr (Sum.inr (v, i)) = (v_i, t)`. -/
abbrev Arc (p q l : ℕ) : Type := Fin q ⊕ (Fin q × Bool × Fin l) ⊕ (Fin p × Fin l)

/-- The end of edge `e` selected by `b` (`false`: first end, `true`: second end). -/
def endp {p q : ℕ} (ends : Fin q → Fin p × Fin p) (e : Fin q) (b : Bool) : Fin p :=
  if b then (ends e).2 else (ends e).1

/-- The source `s`. -/
def sN (p q l : ℕ) : Node p q l := Sum.inl false

/-- The sink `t`. -/
def tN (p q l : ℕ) : Node p q l := Sum.inl true

/-- The arc `(s, u_e)` of `E_s`. -/
def aA {p q l : ℕ} (e : Fin q) : Arc p q l := Sum.inl e

/-- The arc `(u_e, v_i)` of `E'`, `v = endp ends e b`. -/
def aB {p q l : ℕ} (e : Fin q) (b : Bool) (i : Fin l) : Arc p q l := Sum.inr (Sum.inl (e, b, i))

/-- The arc `(v_i, t)` of `E_i`. -/
def aC {p q l : ℕ} (v : Fin p) (i : Fin l) : Arc p q l := Sum.inr (Sum.inr (v, i))

/-- The digraph `G` of the proof of Theorem 4.4. -/
def vcG {p q : ℕ} (ends : Fin q → Fin p × Fin p) (l : ℕ) : Digraph (Node p q l) (Arc p q l) where
  tail
    | Sum.inl _ => Sum.inl false
    | Sum.inr (Sum.inl (e, _, _)) => Sum.inr (Sum.inl e)
    | Sum.inr (Sum.inr (v, i)) => Sum.inr (Sum.inr (v, i))
  head
    | Sum.inl e => Sum.inr (Sum.inl e)
    | Sum.inr (Sum.inl (e, b, i)) => Sum.inr (Sum.inr (endp ends e b, i))
    | Sum.inr (Sum.inr _) => Sum.inl true

/-- `S` avoids `E'`: it contains no arc `(u_e, v_i)`. -/
def AvoidsE' {p q l : ℕ} (S : Finset (Arc p q l)) : Prop :=
  ∀ e b i, aB e b i ∉ S

end IdentifyControl.VCG


