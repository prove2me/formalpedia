-- Prove2me | Definitions.hex_84.hex_39.Def_ScroogeSRQC_Main_Coarse
-- name    : ScroogeSRQC_Main_Coarse
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:03.225188+00:00
-- url     : https://prove2.me/theorems/8439254e-0457-5c72-a7c6-0f0d2b91b71e
-- title:
--   The coarse-grained circuit model, conditions 1–5, $W_{\partial B}(I)$, $G_I$ and the proxy error $\Xi^{(0)}_{2,1}$
-- statement:
--   1. **Coarse-grained model (B 1).** $G=(V,E)$ is a subgraph of $\mathbb Z^2$ with an edge between every two vertices at unit distance; each vertex $v$ hosts $\xi\deg(v)$ qubits, $\xi$ qubits $Q(v,e)$ for each incident edge $e$. Layer 1 applies an independent Haar-random $2\xi$-qubit gate to $Q(v_1,e)\cup Q(v_2,e)$ for each edge $e=\{v_1,v_2\}$; layer 2 applies an independent Haar-random gate to $Q(v)$ for each vertex. For a partition $V=ABC$, $U_{AB}$ consists of the vertex gates of $A\cup B$ and the edge gates of edges touching $A\cup B$.
--   2. **Conditions 1–5 (PDF p. 17)** with parameters $r_{AC},l_C$, a reference vertex $v^\star$ and a region $R_C$: $G$ connected; $C$ connected and every component of $A$ simply connected (the union of the unit squares centred at its vertices is simply connected in $\mathbb R^2$); $\mathrm{dist}(A,C)\ge r_{AC}$; $v^\star\in R_C\subseteq C$ with $R_C$ simply connected; and every dual-connected set of edges meeting the boundary of $R_C$ or of $A\cup B$ whose removal disconnects a component $A_i$ from $v^\star$ or from another $A_j$ has at least $l_C$ edges. Also $\mathrm{dist}(A,C)>1$.
--   3. **Ising weights (Eqs. (B10)–(B11), $k=2$).** Spins $\pi_v\in\{I,S\}$ on $C$ have weight $\prod_{\text{edges in }C}\sum_{\tau\in S_2}(2^{-\xi})^{d(\tau,\sigma_e)+d(\tau,I)}$, i.e. $1+2^{-2\xi}$ per edge with equal spins and $2\cdot2^{-\xi}$ per edge with different spins; $p^{(2)}[\pi_C]$ is the normalized weight.
--   4. **$G_I$ (Eq. (B64)).** Contours are maximal dual-connected sets of edges of $C$ with different spins; after removing the contours contained in $R_C$ and not connected to $\partial C$ (flipping their interior), $\pi_C\in G_I$ iff the spin at $v^\star$ is $I$.
--   5. **$W_{\partial B}(I)=\sum_{\pi_C}p^{(2)}[\pi_C]\mathbf 1(\pi_C\in G_I)V_{\partial B}(\pi_{\partial B})$** (Eq. (B33)), where $\partial B\subseteq C$ are the vertices adjacent to $B$ and $V_{\partial B}(\pi)$ swaps the two copies of every qubit of a vertex with $\pi_v=S$.
--   6. With the unnormalized state $|\tilde\psi_{A\partial B}(x_B)\rangle=\langle x_B|U_{AB}|0\rangle$ (Eq. (B36)), $p_{x_B}=\operatorname{tr}\tilde\psi$ and $\langle M\rangle=\operatorname{tr}(M\tilde\psi^{\otimes2})$, the **proxy error** is
--   $$\Xi^{(0)}_{2,1}[O]=\frac{\big(\mathbb E_{U_{AB}}\sum_{x_B}\langle O\otimes W_{\partial B}(I)\rangle\big)\big(\mathbb E_{U_{AB}}\sum_{x_B}p_{x_B}^2\big)}{\big(\mathbb E_{U_{AB}}\sum_{x_B}\langle O\rangle\big)\big(\mathbb E_{U_{AB}}\sum_{x_B}\langle W_{\partial B}(I)\rangle\big)}$$
--   (Eq. (B37) at $t=0,s=1,k=2$).
--
--   This is the quantity bounded in Proposition 1.
--
--   **Formalization Note** Edges are unordered pairs of lattice points. Dual adjacency of two edges means that they are distinct sides of a common unit face. "Not connected to $\partial C$" means no edge of the contour is dual-adjacent to an edge with exactly one endpoint in $C$. The interior of a contour is the set of vertices of $C$ that, once the contour's edges are removed, are not connected inside $C$ to a vertex of $C\setminus R_C$ or to a vertex of $C$ with a neighbour outside $C$; removing the contour flips these spins. Operators on $A$ and on $\partial B$ act on all qubits outside $B$ (identity elsewhere); the qubits of $C$ not touched by $U_{AB}$ are in $|0\rangle$, on which the swaps act trivially.
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix B: B 1 (PDF pp. 16–17, conditions 1–5), B 2 (Eqs. (B10)–(B11)), B 5 (Eqs. (B33), (B36), (B37), first line of (B44)), B 6–7 (contours, Eq. (B64))

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic

/-!
# The coarse-grained circuit model, conditions 1–5 and the proxy error `Ξ^{(0)}_{2,1}`

Liu, McGinley, Schuster, Gosset, arXiv:2608.12255v1, Appendix B:
* B 1 (PDF pp. 16–17): the coarse-grained architecture on a graph `G = (V, E)` with `ξ` qubits
  `Q(v, e)` per edge-end, a Haar-random `2ξ`-qubit gate per edge (layer 1) and a Haar-random
  `ξ·deg(v)`-qubit gate per vertex (layer 2); `U_AB` (the gates in the backward lightcone of
  `A ∪ B`); conditions 1–5 on the partition `ABC` (PDF p. 17);
* B 2 (PDF pp. 18–19): the `k = 2` (Ising) weights `p[π_C] ∝ e^{-H[π_C]}`,
  `h(σ) = -log Σ_τ (2^{-ξ})^{d(τ,σ)+d(τ,I)}` (Eq. (B11)), and the permutation operators `V(π)`;
* B 5 (PDF pp. 22–23): the operator `W_{∂B}(I)` (Eq. (B33)), the unnormalized state
  `ψ̃_{A∂B}(x_B)` (Eq. (B36)) and the proxy `Ξ^{(t)}_{k,s}[O_A]` (Eq. (B37)) at `t = 0, s = 1,
  k = 2`;
* B 6–7 (PDF pp. 27–30): contours (maximal dual-connected sets of open edges), `c`-contours, and
  the subsets `G_τ` (Eq. (B64)).

Vertices are points of `ℤ²`; an edge is an unordered pair `s(u, v)` of lattice neighbours. A spin
configuration of the `k = 2` model assigns `false` (the identity `I`) or `true` (the swap `S`) to
each vertex.
-/

noncomputable section

namespace ScroogeSRQC.Main

open Matrix MeasureTheory
open QAdvFew.PoQOracle.Supplement

/-- Points of the square lattice `ℤ²`. -/
abbrev Z2 := ℤ × ℤ

/-- Lattice neighbours: points at unit distance. -/
def latAdj (u v : Z2) : Prop := |u.1 - v.1| + |u.2 - v.2| = 1

instance (u v : Z2) : Decidable (latAdj u v) := by unfold latAdj; infer_instance

/-- The graph `G` on the vertex set `V`: an edge between every pair of vertices of `V` at unit
distance (condition 1, PDF p. 17). -/
def cgGraph (V : Finset Z2) : SimpleGraph Z2 :=
  SimpleGraph.fromRel (fun u v => u ∈ V ∧ v ∈ V ∧ latAdj u v)

/-- The edges of `G`. -/
def edgeFin (V : Finset Z2) : Finset (Sym2 Z2) :=
  ((V ×ˢ V).filter (fun p => latAdj p.1 p.2)).image (fun p => s(p.1, p.2))

/-- The graph distance in `G` between two vertex sets (`0` if one is empty). -/
def cgDist (V X Y : Finset Z2) : ℕ :=
  sInf {r | ∃ x ∈ X, ∃ y ∈ Y, r = (cgGraph V).dist x y}

/-- The vertex boundary `∂X` of `X` in `G`: the vertices of `X` with a `G`-neighbour outside `X`. -/
def cgBdry (V X : Finset Z2) : Finset Z2 :=
  X.filter (fun v => ∃ u ∈ V, latAdj v u ∧ u ∉ X)

/-- The edges of `G` with exactly one endpoint in `X` (the boundary of `X` as an edge set). -/
def bdryEdges (V X : Finset Z2) : Set (Sym2 Z2) :=
  {e | ∃ u v, e = s(u, v) ∧ u ∈ X ∧ v ∈ V ∧ v ∉ X ∧ latAdj u v}

/-! ## Planar geometry: squares, simple connectivity, dual connectivity -/

/-- `X_A = ⋃_{v ∈ A} [i_v - 1/2, i_v + 1/2] × [j_v - 1/2, j_v + 1/2] ⊆ ℝ²` (PDF p. 17). -/
def squareUnion (X : Finset Z2) : Set (ℝ × ℝ) :=
  ⋃ v ∈ X, Set.Icc ((v.1 : ℝ) - 1 / 2) ((v.1 : ℝ) + 1 / 2) ×ˢ
    Set.Icc ((v.2 : ℝ) - 1 / 2) ((v.2 : ℝ) + 1 / 2)

/-- A vertex set is **simply connected** if `X_A` is a simply connected region of `ℝ²`
(PDF p. 17). -/
def IsSimplyConnectedVerts (X : Finset Z2) : Prop :=
  SimplyConnectedSpace ↥(squareUnion X)

/-- The four edges of the unit face with lower-left corner `(a, b)`. -/
def faceEdges (a b : ℤ) : Set (Sym2 Z2) :=
  {s((a, b), (a + 1, b)), s((a, b), (a, b + 1)), s((a + 1, b), (a + 1, b + 1)),
    s((a, b + 1), (a + 1, b + 1))}

/-- Two edges are **dual-adjacent** (face-connected) if they are distinct edges of a common unit
face, i.e. their dual edges share an endpoint (PDF pp. 27–29). -/
def DualAdj (e f : Sym2 Z2) : Prop :=
  e ≠ f ∧ ∃ a b : ℤ, e ∈ faceEdges a b ∧ f ∈ faceEdges a b

/-- Dual adjacency inside the edge set `O`. -/
def dualIn (O : Set (Sym2 Z2)) : SimpleGraph (Sym2 Z2) :=
  SimpleGraph.fromRel (fun e f => e ∈ O ∧ f ∈ O ∧ DualAdj e f)

/-- The graph `(V, E \ Eγ)`: `G` with the edges of `Eγ` removed (here restricted to the vertices
of `X`). -/
def cutGraph (X : Finset Z2) (Eγ : Set (Sym2 Z2)) : SimpleGraph Z2 :=
  SimpleGraph.fromRel (fun u v => u ∈ X ∧ v ∈ X ∧ latAdj u v ∧ s(u, v) ∉ Eγ)

/-- The connected component of `a` in the subgraph of `G` induced on `A` (a component `A_i`). -/
def compOf (A : Finset Z2) (a : Z2) : Finset Z2 :=
  by classical exact A.filter (fun b => (cgGraph A).Reachable a b)

/-! ## Conditions 1–5 (PDF p. 17) -/

/-- The partition `V = A ⊔ B ⊔ C`, `dist(A, C) > 1` (PDF p. 16), and **conditions 1–5** with the
length parameters `r_AC`, `l_C`, the reference vertex `v*` and the region `R_C`:
1. `G` is a connected subgraph of `ℤ²` (with all unit-distance edges);
2. `C` is connected and every connected component of `A` is simply connected;
3. `dist(A, C) ≥ r_AC`;
4. `v* ∈ R_C ⊆ C` with `R_C` simply connected;
5. (minimum cut) every dual-connected set of edges `Eγ` that intersects the boundary of `R_C` or
   the boundary of `A ∪ B` and whose removal disconnects a component `A_i` from `v*` or from
   another component `A_j` has `|Eγ| ≥ l_C`. -/
def CoarseConditions (V A B C : Finset Z2) (vstar : Z2) (RC : Finset Z2) (rAC lC : ℕ) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = V ∧ 1 < cgDist V A C ∧
  -- condition 1
  V.Nonempty ∧ (∀ u ∈ V, ∀ v ∈ V, (cgGraph V).Reachable u v) ∧
  -- condition 2
  C.Nonempty ∧ (∀ u ∈ C, ∀ v ∈ C, (cgGraph C).Reachable u v) ∧
  (∀ a ∈ A, IsSimplyConnectedVerts (compOf A a)) ∧
  -- condition 3
  rAC ≤ cgDist V A C ∧
  -- condition 4
  vstar ∈ RC ∧ RC ⊆ C ∧ IsSimplyConnectedVerts RC ∧
  -- condition 5
  (∀ Eγ : Finset (Sym2 Z2), Eγ ⊆ edgeFin V → Eγ.Nonempty →
    (∀ e ∈ Eγ, ∀ f ∈ Eγ, (dualIn (Eγ : Set (Sym2 Z2))).Reachable e f) →
    (∃ e ∈ Eγ, e ∈ bdryEdges V RC ∨ e ∈ bdryEdges V (A ∪ B)) →
    (∃ a ∈ A, ¬ (cutGraph V Eγ).Reachable a vstar ∨
      ∃ a' ∈ A, a' ∉ compOf A a ∧ ¬ (cutGraph V Eγ).Reachable a a') →
    lC ≤ Eγ.card)

/-! ## The coarse-grained circuit (PDF p. 16) -/

/-- The qubits: `((v, w), i)` is the `i`-th of the `ξ` qubits `Q(v, e)` of vertex `v` assigned to
the edge `e = {v, w}`. -/
def qubitFin (V : Finset Z2) (ξ : ℕ) : Finset ((Z2 × Z2) × Fin ξ) :=
  ((V ×ˢ V) ×ˢ (Finset.univ : Finset (Fin ξ))).filter (fun t => latAdj t.1.1 t.1.2)

/-- The register of the coarse-grained model (`n = ξ Σ_v deg(v)` qubits). -/
abbrev CQ (V : Finset Z2) (ξ : ℕ) := ↥(qubitFin V ξ)

/-- The vertex hosting a qubit. -/
def vertexOf {V : Finset Z2} {ξ : ℕ} (q : CQ V ξ) : Z2 := q.1.1.1

/-- The edge to which a qubit is assigned. -/
def edgeOf {V : Finset Z2} {ξ : ℕ} (q : CQ V ξ) : Sym2 Z2 := s(q.1.1.1, q.1.1.2)

/-- `Q(v)`: the qubits of vertex `v`. -/
def vQ (V : Finset Z2) (ξ : ℕ) (v : Z2) : Finset (CQ V ξ) :=
  Finset.univ.filter (fun q => vertexOf q = v)

/-- `Q(v1, e) ∪ Q(v2, e)`: the qubits acted on by the gate of the edge `e = {v1, v2}`. -/
def eQ (V : Finset Z2) (ξ : ℕ) (e : Sym2 Z2) : Finset (CQ V ξ) :=
  Finset.univ.filter (fun q => edgeOf q = e)

/-- The qubits of the vertices of `X`. -/
def qubitsIn (V : Finset Z2) (ξ : ℕ) (X : Finset Z2) : Finset (CQ V ξ) :=
  Finset.univ.filter (fun q => vertexOf q ∈ X)

/-- The first-layer gates: a `2ξ`-qubit unitary for every edge. -/
abbrev EdgeGates (V : Finset Z2) (ξ : ℕ) :=
  (e : ↥(edgeFin V)) → Matrix.unitaryGroup (↥(eQ V ξ e.1) → Bool) ℂ

/-- The second-layer gates: a `ξ·deg(v)`-qubit unitary for every vertex. -/
abbrev VertexGates (V : Finset Z2) (ξ : ℕ) :=
  (v : ↥V) → Matrix.unitaryGroup (↥(vQ V ξ v.1) → Bool) ℂ

/-- The coarse-grained random circuit: all gates independent and Haar random. -/
def cgLaw (V : Finset Z2) (ξ : ℕ) : Measure (EdgeGates V ξ × VertexGates V ξ) :=
  (Measure.pi (fun e => haarU (↥(eQ V ξ e.1) → Bool))).prod
    (Measure.pi (fun v => haarU (↥(vQ V ξ v.1) → Bool)))

/-- The operator `G` on the qubits `S`, tensored with the identity elsewhere. -/
def embedSub {Q : Type} [Fintype Q] [DecidableEq Q] (S : Finset Q)
    (G : Matrix (↥S → Bool) (↥S → Bool) ℂ) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  fun x y => if (∀ q, q ∉ S → x q = y q) then G (restr S x) (restr S y) else 0

/-- `U_AB`: the gates in the backward lightcone of `A ∪ B`, namely the vertex gates of `A ∪ B`
applied after the edge gates of all edges with an endpoint in `A ∪ B`. -/
def cgUAB (V : Finset Z2) (ξ : ℕ) (AB : Finset Z2) (g : EdgeGates V ξ × VertexGates V ξ) :
    Matrix (CQ V ξ → Bool) (CQ V ξ → Bool) ℂ :=
  ((V.attach.filter (fun v => v.1 ∈ AB)).toList.map
      (fun v => embedSub (vQ V ξ v.1) (g.2 v : Matrix _ _ ℂ))).prod *
    (((edgeFin V).attach.filter (fun e => ∃ v ∈ AB, v ∈ e.1)).toList.map
      (fun e => embedSub (eQ V ξ e.1) (g.1 e : Matrix _ _ ℂ))).prod

/-- The qubits not in `B`, carrying `ψ̃_{A∂B}`. -/
def nonB (V : Finset Z2) (ξ : ℕ) (B : Finset Z2) : Finset (CQ V ξ) :=
  Finset.univ.filter (fun q => vertexOf q ∉ B)

/-- Two copies of the register outside `B` form a finite type (an explicit instance: the default
instance search exceeds its size limit on this type). -/
instance instFintypeTwoCopyNonB (V : Finset Z2) (ξ : ℕ) (B : Finset Z2) :
    Fintype (Fin 2 → ↥(nonB V ξ B) → Bool) :=
  letI : Fintype (↥(nonB V ξ B) → Bool) := inferInstance
  inferInstance

/-- **The unnormalized post-measurement state** `|ψ̃_{A∂B}(x_B)⟩ = ⟨x_B|U_AB|0⟩` (Eq. (B36)) on the
qubits outside `B` (those of `C` not touched by `U_AB` remain in `|0⟩`). -/
def tildePsi (V : Finset Z2) (ξ : ℕ) (A B : Finset Z2) (g : EdgeGates V ξ × VertexGates V ξ)
    (xb : ↥(qubitsIn V ξ B) → Bool) : (↥(nonB V ξ B) → Bool) → ℂ :=
  fun y => (cgUAB V ξ (A ∪ B) g *ᵥ ket (zeroAssign (CQ V ξ)))
    (glue (glue (zeroAssign (CQ V ξ)) (qubitsIn V ξ B) xb) (nonB V ξ B) y)

/-! ## Two-copy operators -/

/-- The two-copy diagonal observable `O_A = Σ_x c_x |x⟩⟨x|^{⊗2}` on `A` (`x` ranging over the
computational basis of the qubits of `A`), tensored with the identity on the other qubits outside
`B`. -/
def obsDiagA (V : Finset Z2) (ξ : ℕ) (A B : Finset Z2) (c : (↥(qubitsIn V ξ A) → Bool) → ℝ) :
    Matrix (Fin 2 → ↥(nonB V ξ B) → Bool) (Fin 2 → ↥(nonB V ξ B) → Bool) ℂ :=
  fun a b => by
    classical
    exact if a = b ∧ (∀ q : ↥(nonB V ξ B), vertexOf q.1 ∈ A → a 0 q = a 1 q) then
      ((c (restr (qubitsIn V ξ A) (glue (zeroAssign (CQ V ξ)) (nonB V ξ B) (a 0))) : ℝ) : ℂ)
    else 0

/-- `V_X(π) ⊗ I`: the two-copy permutation operator that swaps the two copies of every qubit at a
vertex `v ∈ X` with `π_v = S` (`true`) and acts as the identity elsewhere. -/
def swapOp (V : Finset Z2) (ξ : ℕ) (B X : Finset Z2) (sp : Z2 → Bool) :
    Matrix (Fin 2 → ↥(nonB V ξ B) → Bool) (Fin 2 → ↥(nonB V ξ B) → Bool) ℂ :=
  fun a b => by
    classical
    exact if (∀ q : ↥(nonB V ξ B),
        if vertexOf q.1 ∈ X ∧ sp (vertexOf q.1) = true then (b 0 q = a 1 q ∧ b 1 q = a 0 q)
        else (b 0 q = a 0 q ∧ b 1 q = a 1 q)) then 1 else 0

/-! ## The Ising model on `C` and the subsets `G_τ` -/

/-- A spin configuration on `C` extended by `I` (`false`) off `C`. -/
def spinExt (C : Finset Z2) (s : ↥C → Bool) : Z2 → Bool :=
  fun v => if h : v ∈ C then s ⟨v, h⟩ else false

/-- The edges of `G` with both endpoints in `X`. -/
def edgesIn (X : Finset Z2) : Finset (Sym2 Z2) :=
  ((X ×ˢ X).filter (fun p => latAdj p.1 p.2)).image (fun p => s(p.1, p.2))

/-- Whether the spins at the two endpoints of an edge differ (the edge is "open"). -/
def edgeOpen (sp : Z2 → Bool) : Sym2 Z2 → Bool :=
  Sym2.lift ⟨fun u v => sp u != sp v, fun u v => by
    show (sp u != sp v) = (sp v != sp u)
    cases sp u <;> cases sp v <;> rfl⟩

/-- The Boltzmann weight `e^{-H[π_C]}` of the `k = 2` model on `C` (Eqs. (B10)–(B11)):
`Π_{edges in C} Σ_{τ ∈ S_2} (2^{-ξ})^{d(τ,σ_e) + d(τ,I)}`, which is `1 + 2^{-2ξ}` for an edge with
equal spins (`σ_e = I`) and `2·2^{-ξ}` for an edge with different spins (`σ_e = S`). -/
def isingWeight (ξ : ℕ) (C : Finset Z2) (s : ↥C → Bool) : ℝ :=
  ∏ e ∈ edgesIn C, if edgeOpen (spinExt C s) e then 2 * (1 / 2 : ℝ) ^ ξ else 1 + (1 / 4 : ℝ) ^ ξ

/-- The distribution `p^{(2)}[π_C] = e^{-H[π_C]} / Σ e^{-H}` of spins on `C` (Eq. (B21)). -/
def isingProb (ξ : ℕ) (C : Finset Z2) (s : ↥C → Bool) : ℝ :=
  isingWeight ξ C s / ∑ s' : ↥C → Bool, isingWeight ξ C s'

/-- The open edges of the configuration inside `C`. -/
def openEdgesIn (C : Finset Z2) (s : ↥C → Bool) : Set (Sym2 Z2) :=
  {e | e ∈ edgesIn C ∧ edgeOpen (spinExt C s) e = true}

/-- The contour through the open edge `e`: its maximal dual-connected set of open edges. -/
def contourThrough (O : Set (Sym2 Z2)) (e : Sym2 Z2) : Set (Sym2 Z2) :=
  {f | f ∈ O ∧ (dualIn O).Reachable e f}

/-- The `c`-contours entirely contained in `R_C` (`Γ^{(c)}[R_C]`, PDF p. 30): contours of the
configuration on `C` that are not connected to the boundary `∂C` (no edge dual-adjacent to an
edge leaving `C`) and whose edges have both endpoints in `R_C`. -/
def contoursInRC (V C RC : Finset Z2) (s : ↥C → Bool) : Set (Set (Sym2 Z2)) :=
  {γ | ∃ e ∈ openEdgesIn C s, γ = contourThrough (openEdgesIn C s) e ∧
    (∀ f ∈ γ, ∀ f' ∈ bdryEdges V C, ¬ DualAdj f f') ∧
    (∀ f ∈ γ, f ∈ edgesIn RC)}

/-- The interior of a contour `γ` of the configuration on `C`: the vertices of `C` that, once the
edges of `γ` are removed, are not connected inside `C` to any anchor vertex (a vertex of
`C \ R_C`, or a vertex of `C` with a `G`-neighbour outside `C`). Removing `γ` flips these
spins (the representative of `γ` that agrees with the configuration away from `R_C`). -/
def contourInterior (V C RC : Finset Z2) (γ : Set (Sym2 Z2)) (v : Z2) : Prop :=
  v ∈ C ∧ ∀ w ∈ C, (w ∉ RC ∨ ∃ u ∈ V, latAdj w u ∧ u ∉ C) → ¬ (cutGraph C γ).Reachable v w

/-- **The subset `G_I`** (Eq. (B64), PDF p. 30): the configurations `π_C` for which, after all
`c`-contours contained in `R_C` are removed, the spin at the reference vertex `v*` is `I`. -/
def InGI (V C RC : Finset Z2) (vstar : Z2) (s : ↥C → Bool) : Prop :=
  xor (spinExt C s vstar)
    (Odd {γ | γ ∈ contoursInRC V C RC s ∧ contourInterior V C RC γ vstar}.ncard) = false

/-- `∂B ⊆ C`: the vertices of `C` sharing an edge with a vertex of `B` (PDF p. 19). -/
def dB (B C : Finset Z2) : Finset Z2 :=
  C.filter (fun v => ∃ u ∈ B, latAdj v u)

/-- **The operator `W_{∂B}(I) = Σ_{π_C} p^{(2)}[π_C] 1(π_C ∈ G_I) V_{∂B}(π_{∂B})`** (Eq. (B33)),
tensored with the identity on the other qubits outside `B`. -/
def opW (V : Finset Z2) (ξ : ℕ) (B C RC : Finset Z2) (vstar : Z2) :
    Matrix (Fin 2 → ↥(nonB V ξ B) → Bool) (Fin 2 → ↥(nonB V ξ B) → Bool) ℂ := by
  classical
  exact ∑ s : ↥C → Bool, (if InGI V C RC vstar s then ((isingProb ξ C s : ℝ) : ℂ) else 0) •
    swapOp V ξ B (dB B C) (spinExt C s)

/-! ## The proxy error (Eq. (B37) at `t = 0, s = 1, k = 2`) -/

/-- `E_{U_AB} Σ_{x_B} ⟨M⟩` with `⟨M⟩ = tr(M ψ̃_{A∂B}(x_B)^{⊗2})`. -/
def cgAvg (V : Finset Z2) (ξ : ℕ) (A B : Finset Z2)
    (M : Matrix (Fin 2 → ↥(nonB V ξ B) → Bool) (Fin 2 → ↥(nonB V ξ B) → Bool) ℂ) : ℝ :=
  ∫ g, ∑ xb : ↥(qubitsIn V ξ B) → Bool, kMoment 2 M (tildePsi V ξ A B g xb) ∂(cgLaw V ξ)

/-- **The proxy error `Ξ^{(0)}_{2,1}[O]`** (Eq. (B37) with `t = 0`, `s = 1`, `k = 2`, written out on
PDF p. 24, first line of Eq. (B44)):
`Ξ = (E Σ_{x_B} ⟨O ⊗ W_{∂B}(I)⟩)(E Σ_{x_B} p_{x_B}²) / ((E Σ_{x_B} ⟨O⟩)(E Σ_{x_B} ⟨W_{∂B}(I)⟩))`,
with `p_{x_B} = tr ψ̃_{A∂B}(x_B)`, so that `p_{x_B}² = ⟨I⟩`. -/
def proxyXi (V : Finset Z2) (ξ : ℕ) (A B C RC : Finset Z2) (vstar : Z2)
    (c : (↥(qubitsIn V ξ A) → Bool) → ℝ) : ℝ :=
  by classical
  exact (cgAvg V ξ A B (obsDiagA V ξ A B c * opW V ξ B C RC vstar) * cgAvg V ξ A B 1) /
    (cgAvg V ξ A B (obsDiagA V ξ A B c) * cgAvg V ξ A B (opW V ξ B C RC vstar))

end ScroogeSRQC.Main


