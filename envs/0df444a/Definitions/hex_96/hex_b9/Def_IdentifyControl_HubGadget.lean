-- Prove2me | Definitions.hex_96.hex_b9.Def_IdentifyControl_HubGadget
-- name    : IdentifyControl_HubGadget
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T09:10:12.694484+00:00
-- url     : https://prove2.me/theorems/96b9c080-5b06-57f1-a107-769960b8403b
-- title:
--   The hub gadget: a corrected digraph for the proof of Theorem 4.4
-- statement:
--   A corrected version of the digraph in the proof of Theorem 4.4.
--
--   Let $I$ be a Set Cover instance with points $x < n$ and subsets $T_0, \dots, T_{r-1}$ (for Vertex Cover: points are edges, subsets are vertices), let $N \ge 1$ be a number of *blocks*, and let $L = N n$ be the number of *copies*. The digraph has the following nodes and arcs.
--
--   1. Nodes: $s$; $u_{x,j}$ for a point $x$ and block $j < N$; $v_{T,j,i}$ for a subset $T$, block $j$ and copy $i < L$; a *hub* $w_i$ for each copy $i$; and $t$.
--   2. Arcs: $(s, u_{x,j})$; $(u_{x,j}, v_{T,j,i})$ whenever $x \in T$; $(v_{T,j,i}, w_i)$; and $(w_i, t)$.
--
--   The $s$-$t$-paths are exactly $s \to u_{x,j} \to v_{T,j,i} \to w_i \to t$ with $x \in T$. The source's digraph corresponds to $N = 1$ without the hubs. There, all copies of an edge share the arc $(s,u_e)$, so the upper bound $|E_s| + \ell k$ on the minimum identifying set fails (see the published `ident_lower`). The hubs separate the copies at total cost $L$, and the $N$ blocks make that cost negligible against $L N \cdot \mathrm{OPT}$.
--
--   The definition consists of the typed digraph `hubG`, the node numbering `num` ($s = 0$, $u_{x,j} = 1 + jn + x$, $v_{T,j,i} = 1 + Nn + (iN + j) r + T$, $w_i = 1 + Nn + LNr + i$, $t = 1 + Nn + LNr + L$; every arc goes from a smaller to a larger number), the arc listing `arcList`, and the explicit instance `hubInst N I` coded as an `STInst`.
--
--   **Formalization Note** Incidences are the subtype `Inc I` of pairs $(x, T)$ with $x \in T$.
-- source:
--   Variant of Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.4, p. 11 (PDF 12) and Fig. 1: the digraph with u_e, v_i, l copies, extended by N blocks and a hub w_i per copy

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_ab.hex_49.Def_SetCoverThreshold_SetCover_Instance

set_option autoImplicit false

/-!
# A corrected gadget for the proof of Theorem 4.4

A variant of the digraph of the proof of Theorem 4.4 (arXiv:2602.16311v1, p. 11): the instance is
a Set Cover instance `I` (for Vertex Cover: points = edges, subsets = vertices), there are `N`
blocks and `L = N · n` copies, and every copy `i` has a hub node `w_i` in front of `t`. Nodes:
`s`, `u_{x,j}` (point `x`, block `j`), `v_{T,j,i}` (subset `T`, block `j`, copy `i`), `w_i`, `t`.
Arcs: `(s, u_{x,j})`, `(u_{x,j}, v_{T,j,i})` for `x ∈ T`, `(v_{T,j,i}, w_i)` and `(w_i, t)`.
-/

namespace IdentifyControl.Hub

open SetCoverThreshold.SetCover

/-- Node type: `Sum.inl false = s`, `Sum.inl true = t`, then `u_{x,j}`, `v_{T,j,i}`, `w_i`. -/
abbrev Node (n r N L : ℕ) : Type := Bool ⊕ (Fin n × Fin N) ⊕ (Fin r × Fin N × Fin L) ⊕ Fin L

/-- The incidences `x ∈ T` of an instance. -/
abbrev Inc (I : SCInstance) : Type := {p : Fin I.n × Fin I.sets.length // p.1 ∈ I.sets.get p.2}

/-- The number of copies, `L = N · n`. -/
def numL (N : ℕ) (I : SCInstance) : ℕ := N * I.n

/-- Arc type: `(s, u_{x,j})`, `(u_{x,j}, v_{T,j,i})` (`x ∈ T`), `(v_{T,j,i}, w_i)`, `(w_i, t)`. -/
abbrev Arc (N : ℕ) (I : SCInstance) : Type :=
  (Fin I.n × Fin N) ⊕ (Inc I × Fin N × Fin (numL N I)) ⊕
    (Fin I.sets.length × Fin N × Fin (numL N I)) ⊕ Fin (numL N I)

/-- The digraph. -/
def hubG (N : ℕ) (I : SCInstance) :
    Digraph (Node I.n I.sets.length N (numL N I)) (Arc N I) where
  tail
    | Sum.inl _ => Sum.inl false
    | Sum.inr (Sum.inl (p, j, _)) => Sum.inr (Sum.inl (p.1.1, j))
    | Sum.inr (Sum.inr (Sum.inl (T, j, i))) => Sum.inr (Sum.inr (Sum.inl (T, j, i)))
    | Sum.inr (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr (Sum.inr i))
  head
    | Sum.inl (x, j) => Sum.inr (Sum.inl (x, j))
    | Sum.inr (Sum.inl (p, j, i)) => Sum.inr (Sum.inr (Sum.inl (p.1.2, j, i)))
    | Sum.inr (Sum.inr (Sum.inl (_, _, i))) => Sum.inr (Sum.inr (Sum.inr i))
    | Sum.inr (Sum.inr (Sum.inr _)) => Sum.inl true

/-- The number of nodes, `2 + N n + L N r + L`. -/
def numNodes (N : ℕ) (I : SCInstance) : ℕ :=
  2 + N * I.n + numL N I * N * I.sets.length + numL N I

lemma lt_mul_aux {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  calc a * B + b < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right _ ha

/-- Numbering of the nodes: `s = 0`, `u_{x,j} = 1 + j n + x`,
`v_{T,j,i} = 1 + N n + (i N + j) r + T`, `w_i = 1 + N n + L N r + i`, `t = 1 + N n + L N r + L`. -/
def num (N : ℕ) (I : SCInstance) : Node I.n I.sets.length N (numL N I) → Fin (numNodes N I)
  | Sum.inl false => ⟨0, by unfold numNodes; omega⟩
  | Sum.inl true => ⟨1 + N * I.n + numL N I * N * I.sets.length + numL N I, by unfold numNodes; omega⟩
  | Sum.inr (Sum.inl (x, j)) => ⟨1 + (j.val * I.n + x.val), by
      have := lt_mul_aux j.isLt x.isLt; unfold numNodes; omega⟩
  | Sum.inr (Sum.inr (Sum.inl (T, j, i))) =>
      ⟨1 + N * I.n + ((i.val * N + j.val) * I.sets.length + T.val), by
      have := lt_mul_aux (lt_mul_aux i.isLt j.isLt) T.isLt; unfold numNodes; omega⟩
  | Sum.inr (Sum.inr (Sum.inr i)) => ⟨1 + N * I.n + numL N I * N * I.sets.length + i.val, by
      have := i.isLt; unfold numNodes; omega⟩

/-- The arcs, listed: first all `(s, u_{x,j})` (block-major), then for every copy `i`, block `j`,
point `x` and subset `T ∋ x` the arc `(u_{x,j}, v_{T,j,i})`, then all `(v_{T,j,i}, w_i)` (copy,
block, subset), then all `(w_i, t)`. -/
def arcList (N : ℕ) (I : SCInstance) : List (Arc N I) :=
  ((List.finRange N).flatMap fun j => (List.finRange I.n).map fun x => Sum.inl (x, j)) ++
  ((List.finRange (numL N I)).flatMap fun i => (List.finRange N).flatMap fun j =>
    (List.finRange I.n).flatMap fun x => (List.finRange I.sets.length).flatMap fun T =>
      if h : x ∈ I.sets.get T then [Sum.inr (Sum.inl (⟨(x, T), h⟩, j, i))] else []) ++
  ((List.finRange (numL N I)).flatMap fun i => (List.finRange N).flatMap fun j =>
    (List.finRange I.sets.length).map fun T => Sum.inr (Sum.inr (Sum.inl (T, j, i)))) ++
  ((List.finRange (numL N I)).map fun i => Sum.inr (Sum.inr (Sum.inr i)))

/-- The explicit instance `(G, s, t)`: nodes `Fin (numNodes N I)`, arcs listed by `arcList` with
(tail, head) numbered by `num`. -/
def hubInst (N : ℕ) (I : SCInstance) : STInst where
  G := ⟨numNodes N I, (arcList N I).map fun a => (num N I ((hubG N I).tail a), num N I ((hubG N I).head a))⟩
  s := num N I (Sum.inl false)
  t := num N I (Sum.inl true)

end IdentifyControl.Hub


