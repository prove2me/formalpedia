-- Prove2me | Definitions.hex_be.hex_9c.Def_HiddenCodeSampling_Torus
-- name    : HiddenCodeSampling_Torus
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:02.439407+00:00
-- url     : https://prove2.me/theorems/be9c95f7-db95-5cf5-b6d5-33e1da929d35
-- title:
--   The square torus: cycle code, cut space, faces, gate pairs, measured and retained edges
-- statement:
--   Let $G$ be the $L\times L$ square torus: vertices $(x,y)\in\mathbb Z_L\times\mathbb Z_L$, a horizontal edge from $(x,y)$ to $(x+1,y)$ (in row $y$) and a vertical edge from $(x,y)$ to $(x,y+1)$ for every vertex, so $|V|=L^2$ and $n=2L^2$. Each edge carries one qubit. For $L\ge3$ the torus is a simple graph.
--
--   1. The **vertex star** of $v$ is the set of edges incident to $v$; the incidence matrix $B_G$ has the stars as rows. The **cycle code** $C_Z=\mathrm{Cyc}(G)=\ker B_G$ consists of the edge sets of even degree at every vertex, and the **cut space** $C_Z^\perp=\mathrm{Cut}(G)$ is the row space of $B_G$, spanned by the stars (Eq. (31)).
--   2. The **face** with lower-left corner $(x,y)$ is the elementary square with boundary edges $h(x,y)$, $h(x,y+1)$, $v(x,y)$, $v(x+1,y)$; its **face bit** on a raw string $x$ is $y(f)=x(e_1)\oplus x(e_2)\oplus x(e_3)\oplus x(e_4)$ (Eq. (34)).
--   3. A **gate pair** is an unordered pair of distinct edges sharing a vertex or lying on a common face: the nearest- and next-nearest-neighbour pairs, eight partners per edge.
--   4. The **measured** edges $M$ are all vertical edges and the horizontal edges of row $0$, a connected spanning subgraph; the **retained** edges $R$ are the horizontal edges of rows $1,\dots,L-1$ (Figure 4).
--
--   These objects carry Theorem 4.3, Proposition 5.2, Lemma C.1 and Eq. (75).
--
--   **Formalization Note** Vertices are `Fin L × Fin L` with arithmetic mod $L$; the edge `(x, y, 0)` is horizontal and `(x, y, 1)` vertical. Gate pairs are elements of `Sym2` of the edge type.
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 2.2, p. 6 (PDF 6); Section 4.1.1, p. 14, Eq. (31); Section 4.1.2, p. 15, Eq. (34); pp. 18-21; Figure 4, p. 17

import Mathlib
import Definitions.hex_fc.hex_b1.Def_HiddenCodeSampling_Basic

namespace HiddenCodeSampling

/-!
# The L × L square torus, its cycle and cut codes, faces and gate pairs

arXiv:2510.05262v2, Section 4.1.1, p. 14 (PDF 14): "Let G be an L × L square torus with N = L²
vertices and n = 2N edges … Each edge labels one physical qubit. Set C_Z = Cyc(G), D = C_Z^⊥ =
Cut(G). (31)" "We apply a controlled-phase rotation on every nearest- and next-nearest-neighbor
pair, together with a programmable single-qubit Z rotation at every qubit." Section 2.2, p. 6:
"We consider undirected and simple graphs"; Definition 2.11 (vertex stars), Definition 2.16
(incidence matrix B_G). Section 4.1.2, p. 15, Eq. (34): "A face is one elementary square of the
physical lattice … y(f) = x(e1) ⊕ x(e2) ⊕ x(e3) ⊕ x(e4)". Section 4.3.2, p. 18: "The Z stabilizers
are supported on cuts, since C_Z^⊥ = Cut(G); vertex stars generate these cuts." p. 20: "Our circuit
includes a controlled-phase gate between every pair of edges incident to the same vertex"; p. 21:
"we allow controlled-phase gates between edge qubits that share a vertex or a face". Figure 4 and
Step 1, p. 17: "let R contain the horizontal edge qubits in rows 1, …, L − 1. Measure all other
qubits, denoted by M".

**Formalization Note.**
* Vertices are `(x, y) ∈ Fin L × Fin L` with arithmetic mod `L`. The edge `(x, y, 0)` is horizontal,
  joining `(x, y)` and `(x+1, y)`, and lies in row `y`; the edge `(x, y, 1)` is vertical, joining
  `(x, y)` and `(x, y+1)`. There are `2L²` edges. The torus is a simple graph exactly when `L ≥ 3`,
  which every statement assumes.
* `Cyc(G)` is the kernel of the incidence matrix (edge sets of even degree at every vertex) and
  `Cut(G)` its row space (spanned by the vertex stars).
* The face with lower-left corner `(x, y)` has boundary edges `(x, y, 0)`, `(x, y+1, 0)`, `(x, y, 1)`,
  `(x+1, y, 1)`.
* A gate pair is an unordered pair of distinct edges that share a vertex or lie on a common face
  (the nearest- and next-nearest-neighbour pairs: six pairs through the endpoints and two
  opposite-side pairs per edge, eight partners in all).
-/

/-- The successor `x + 1 mod L` in `Fin L`. -/
def succMod {L : ℕ} (x : Fin L) : Fin L :=
  ⟨(x.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2)⟩

/-- Vertices of the `L × L` square torus. -/
abbrev TVertex (L : ℕ) := Fin L × Fin L

/-- Edges (qubits) of the `L × L` square torus: `(x, y, 0)` horizontal, `(x, y, 1)` vertical. -/
abbrev TEdge (L : ℕ) := Fin L × Fin L × Fin 2

/-- The first endpoint `(x, y)` of the edge `(x, y, d)`. -/
def TEdge.src {L : ℕ} (e : TEdge L) : TVertex L := (e.1, e.2.1)

/-- The second endpoint: `(x+1, y)` for a horizontal edge, `(x, y+1)` for a vertical edge. -/
def TEdge.tgt {L : ℕ} (e : TEdge L) : TVertex L :=
  if e.2.2 = 0 then (succMod e.1, e.2.1) else (e.1, succMod e.2.1)

/-- `v` is an endpoint of `e`. -/
def IsEndpoint {L : ℕ} (v : TVertex L) (e : TEdge L) : Prop := v = e.src ∨ v = e.tgt

open Classical in
/-- The vertex–edge incidence matrix `B_G` (Definition 2.16, Eq. (10)); its row `v` is the vertex
star of `v` (Definition 2.11). -/
noncomputable def incidence (L : ℕ) : Matrix (TVertex L) (TEdge L) (ZMod 2) :=
  fun v e => if IsEndpoint v e then 1 else 0

/-- The cycle code `C_Z = Cyc(G) = ker B_G`: edge sets with even degree at every vertex. -/
noncomputable def cycleCode (L : ℕ) : Submodule (ZMod 2) (TEdge L → ZMod 2) :=
  LinearMap.ker (Matrix.mulVecLin (incidence L))

/-- The cut space `C_Z^⊥ = Cut(G)`: the row space of `B_G`, spanned by the vertex stars. -/
noncomputable def cutSpace (L : ℕ) : Submodule (ZMod 2) (TEdge L → ZMod 2) :=
  LinearMap.range (Matrix.mulVecLin (incidence L).transpose)

open Classical in
/-- The boundary of the face with lower-left corner `f = (x, y)`: the edges `(x, y, 0)`,
`(x, y+1, 0)`, `(x, y, 1)` and `(x+1, y, 1)`. -/
noncomputable def faceVec {L : ℕ} (f : TVertex L) : TEdge L → ZMod 2 := fun e =>
  if e = (f.1, f.2, 0) ∨ e = (f.1, succMod f.2, 0) ∨ e = (f.1, f.2, 1) ∨ e = (succMod f.1, f.2, 1)
  then 1 else 0

/-- The face bit `y(f) = x(e₁) ⊕ x(e₂) ⊕ x(e₃) ⊕ x(e₄)` of a raw string `x` (Eq. (34)). -/
noncomputable def faceBits {L : ℕ} (x : TEdge L → ZMod 2) : TVertex L → ZMod 2 :=
  fun f => dot (faceVec f) x

/-- A gate pair: an unordered pair of distinct edges sharing a vertex or lying on a common face. -/
def IsGatePair {L : ℕ} (s : Sym2 (TEdge L)) : Prop :=
  ¬ s.IsDiag ∧ ((∃ v, ∀ e ∈ s, IsEndpoint v e) ∨ (∃ f : TVertex L, ∀ e ∈ s, faceVec f e = 1))

open Classical in
/-- The set of gate pairs: every pair carrying a controlled-phase gate. -/
noncomputable def gatePairs (L : ℕ) : Finset (Sym2 (TEdge L)) :=
  Finset.univ.filter IsGatePair

open Classical in
/-- The indicator vector of the support of a pair `{p, q}` (equal to `e_p + e_q` for `p ≠ q`). -/
noncomputable def pairVec {L : ℕ} (s : Sym2 (TEdge L)) : TEdge L → ZMod 2 :=
  fun e => if e ∈ s then 1 else 0

/-- The measured edges `M` of Figure 4 (p. 17): all vertical edges and the horizontal edges of
row `0`. -/
def IsMeasured {L : ℕ} (e : TEdge L) : Prop := e.2.2 = 1 ∨ e.2.1.val = 0

/-- The retained edges `R` of Figure 4: the horizontal edges in rows `1, …, L − 1`. -/
def IsRetained {L : ℕ} (e : TEdge L) : Prop := ¬ IsMeasured e

end HiddenCodeSampling


