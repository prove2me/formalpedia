-- Prove2me | Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
-- name    : GalazkaWdowicka2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T09:44:09.539669+00:00
-- url     : https://prove2.me/theorems/5617faa5-a0b6-5bfe-832e-726618a87334
-- title:
--   Gałązka and Wdowicka (2026): subdivided coronas and certified domination
-- statement:
--   The subdivided corona $G(H,\mathbf r)$: attach $r_v$ pendant edges at each vertex $v$ of a finite simple graph $H$, then subdivide every edge once. Vertices are the base vertices, the arm middles $u_{v,i}$, the leaves $\ell_{v,i}$ and the inserted vertices $w_e$. Also defined: domination, certified domination (no member has exactly one neighbour outside), $\gamma$, $\mathrm{cer}$, minimum sets and their number, $R=\sum r_v$, $f_{\mathbf b}(X)=\sum_{v\in X}b_v+|E(H-X)|$ with $b_v=r_v+1$, the canonical set $\Phi(X)$, vertex covers and $\tau$, simple $\mathbf b$-matchings and $\nu_{\mathbf b}$, the path cover number, and the two-leaf extension of Proposition 5.3.
-- source:
--   M. Gałązka, H. Wdowicka, Minimum certified dominating sets in subdivided corona graphs, arXiv:2612.01611v1 (2026), Sections 1 to 5

import Mathlib

/-!
# Gałązka and Wdowicka (2026): certified domination in subdivided coronas

Definitions for M. Gałązka, H. Wdowicka, "Minimum certified dominating sets in subdivided corona
graphs", arXiv:2612.01611v1 (2026).

The base is a finite simple graph `H` on `V`. Attach `r v` new leaves to each vertex `v` and then
subdivide every edge once (both the base edges and the new leaf edges). The resulting graph
`corona H r` has four kinds of vertices:
* `Sum.inl v`: the base vertex `v`;
* `Sum.inr (Sum.inl ⟨v, i⟩)`: the middle vertex `u_{v,i}` of the `i`-th arm at `v`;
* `Sum.inr (Sum.inr (Sum.inl ⟨v, i⟩))`: the leaf `ℓ_{v,i}` at the tip of that arm;
* `Sum.inr (Sum.inr (Sum.inr e))`: the vertex `w_e` inserted into the base edge `e`.
-/

namespace GalazkaWdowicka2026

open Finset

/-- The vertex type of the subdivided corona `G(H, r)`. -/
abbrev CV {V : Type*} (H : SimpleGraph V) (r : V → ℕ) :=
  V ⊕ (Σ v, Fin (r v)) ⊕ (Σ v, Fin (r v)) ⊕ H.edgeSet

/-- One direction of each edge of `G(H, r)`: base `v` to middle `u_{v,i}`, middle `u_{v,i}` to
leaf `ℓ_{v,i}`, and base `v` to `w_e` whenever `v` is an end of `e`. -/
def crel {V : Type*} (H : SimpleGraph V) (r : V → ℕ) : CV H r → CV H r → Prop
  | Sum.inl v, Sum.inr (Sum.inl p) => p.1 = v
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inr (Sum.inl q)) => p = q
  | Sum.inl v, Sum.inr (Sum.inr (Sum.inr e)) => v ∈ (e : Sym2 V)
  | _, _ => False

/-- The subdivided corona `G(H, r)`. -/
def corona {V : Type*} (H : SimpleGraph V) (r : V → ℕ) : SimpleGraph (CV H r) :=
  SimpleGraph.fromRel (crel H r)

section General

variable {W : Type*} [Fintype W]

/-- `D` dominates `G`: every vertex outside `D` has a neighbour in `D`. -/
def IsDominating (G : SimpleGraph W) (D : Finset W) : Prop :=
  ∀ x, x ∉ D → ∃ y ∈ D, G.Adj x y

open Classical in
/-- `D` is a certified dominating set: it dominates, and no member of `D` has exactly one
neighbour outside `D`. -/
def IsCertDom (G : SimpleGraph W) (D : Finset W) : Prop :=
  IsDominating G D ∧ ∀ x ∈ D, (univ.filter (fun y => G.Adj x y ∧ y ∉ D)).card ≠ 1

/-- The domination number `γ(G)`. -/
noncomputable def domNum (G : SimpleGraph W) : ℕ :=
  sInf {k | ∃ D : Finset W, IsDominating G D ∧ D.card = k}

/-- The certified domination number `γ_cer(G)`. -/
noncomputable def cerNum (G : SimpleGraph W) : ℕ :=
  sInf {k | ∃ D : Finset W, IsCertDom G D ∧ D.card = k}

/-- `D` is a minimum certified dominating set. -/
def IsMinCertDom (G : SimpleGraph W) (D : Finset W) : Prop :=
  IsCertDom G D ∧ ∀ D' : Finset W, IsCertDom G D' → D.card ≤ D'.card

open Classical in
/-- `M_cer(G)`: the number of minimum certified dominating vertex sets of `G`. -/
noncomputable def minCertCount (G : SimpleGraph W) : ℕ :=
  (univ.filter (fun D : Finset W => IsMinCertDom G D)).card

end General

section Base

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- `R = ∑ r_v`, the number of attached leaves. -/
def R (r : V → ℕ) : ℕ := ∑ v, r v

/-- The edges of `H - X`: base edges with neither end in `X`. -/
def uncovered (X : Finset V) : Finset (Sym2 V) :=
  H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∉ X)

/-- The cost `f_b(X) = ∑_{v ∈ X} b_v + |E(H - X)|` for a general weight `b`. -/
def fcostB (b : V → ℕ) (X : Finset V) : ℕ :=
  ∑ v ∈ X, b v + (uncovered H X).card

/-- The cost with `b_v = r_v + 1`. -/
def fcost (r : V → ℕ) (X : Finset V) : ℕ := fcostB H (fun v => r v + 1) X

/-- `X` minimises `f_b` with `b_v = r_v + 1`. -/
def IsFMin (r : V → ℕ) (X : Finset V) : Prop := ∀ Y : Finset V, fcost H r X ≤ fcost H r Y

/-- `min_X f_b(X)` with `b_v = r_v + 1`. -/
noncomputable def fmin (r : V → ℕ) : ℕ := sInf (Set.range (fcost H r))

/-- The canonical set `Φ(X)`: `X`, all arm middles, the leaves at `X`, and `w_e` for every base
edge `e` with neither end in `X`. -/
def Phi (r : V → ℕ) (X : Finset V) : Finset (CV H r) :=
  X.disjSum (univ.disjSum ((X.sigma fun _ => univ).disjSum
    ((uncovered H X).subtype (· ∈ H.edgeSet))))

/-- `C` is a vertex cover of `H`. -/
def IsVertexCover (C : Finset V) : Prop := ∀ e ∈ H.edgeSet, ∃ v ∈ C, v ∈ e

/-- The vertex cover number `τ(H)`. -/
noncomputable def coverNum : ℕ := sInf {k | ∃ C : Finset V, IsVertexCover H C ∧ C.card = k}

/-- `M` is a simple `b`-matching: a set of edges of `H` with at most `b v` edges at each `v`. -/
def IsBMatching (b : V → ℕ) (M : Finset (Sym2 V)) : Prop :=
  M ⊆ H.edgeFinset ∧ ∀ v, (M.filter (fun e => v ∈ e)).card ≤ b v

/-- The maximum size `ν_b(H)` of a simple `b`-matching. -/
noncomputable def bMatchNum (b : V → ℕ) : ℕ :=
  sSup {k | ∃ M : Finset (Sym2 V), IsBMatching H b M ∧ M.card = k}

/-- The minimum number `pc(T)` of vertex-disjoint paths covering all vertices: `n - |M|`
minimised over edge sets `M` of `T` forming a linear forest (maximum degree two, acyclic).
Single-vertex paths are allowed. -/
noncomputable def pathCoverNum : ℕ :=
  sInf {p | ∃ M : Finset (Sym2 V), M ⊆ H.edgeFinset ∧
    (∀ v, (M.filter (fun e => v ∈ e)).card ≤ 2) ∧
    (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).IsAcyclic ∧ p = Fintype.card V - M.card}

end Base

/-! ## The counting construction of Proposition 5.3 -/

/-- The base of Proposition 5.3: `Q` together with two new leaves `(v, 0), (v, 1)` at each `v`. -/
def leafExt {V : Type*} (Q : SimpleGraph V) : SimpleGraph (V ⊕ (V × Fin 2)) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | Sum.inl u, Sum.inl v => Q.Adj u v
    | Sum.inl u, Sum.inr p => p.1 = u
    | _, _ => False

/-- The leaf counts of Proposition 5.3: `r_v = d_Q(v) + 1` on `Q`, and `1` at each new leaf. -/
noncomputable def leafExtR {V : Type*} [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj] :
    V ⊕ (V × Fin 2) → ℕ
  | Sum.inl v => Q.degree v + 1
  | Sum.inr _ => 1

end GalazkaWdowicka2026


