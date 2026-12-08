-- Prove2me | Definitions.hex_27.hex_db.Def_RedundancyFreeHam_Glass
-- name    : RedundancyFreeHam_Glass
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:35.430834+00:00
-- url     : https://prove2.me/theorems/27db2c19-199a-50c7-8750-c15adae25aad
-- title:
--   The anticommutation-glass Hamiltonian $H_G$, $Z_{n,G}$, MAXCUT and the factor-two gap problem
-- statement:
--   Let $n=4^s$ and label the $n$ qubits and the $n$ generators of a block by the field $F=\mathbb F_{4^s}$. For $\alpha\in F$ put $A_\alpha(x,y)=\delta_{xy}+\operatorname{tr}_F(\alpha xy)$ over $\mathbb F_2$ (Eq. (34)). Given a graph $G=(V,E)$ on $N$ vertices, nonzero field elements $\alpha_v$ with $\alpha_u\ne\alpha_v$ on adjacent vertices, and an orientation of every edge, place a block of $n$ qubits at each vertex and $n$ ancillas $c_{e,i}$ on each edge. With $D_{v,i}=\prod_j Z_{v,j}^{A_{\alpha_v}(i,j)}$,
--
--   $$H_G=-\sum_{v}\sum_i\bigl(X_{v,i}+D_{v,i}\bigr)-\tilde J\sum_{e=(u,v)}\sum_i\bigl(X_{u,i}D_{v,i}X_{c_e,i}+D_{u,i}X_{v,i}Z_{c_e,i}\bigr)$$
--
--   (Eqs. (32)-(33)). For positive integers $t\le b$, $\beta=b/\sqrt n$ and $\tilde J=t/b$ (Eq. (36)), and the normalized partition function is
--
--   $$Z_{n,G}=2^{-n(N+M)}\operatorname{Tr}e^{-\beta H_G}\qquad(37).$$
--
--   $\mathrm{MAXCUT}(G)$ is the maximum number of edges cut by a two-colouring of $V$. The computational problem behind Theorem 2 takes a cubic graph (as an edge list) and a positive rational $q$; it is a YES instance if $Z_{n,G}\ge4q$ and a NO instance if $Z_{n,G}<q$. Any factor-two approximation $f$ ($Z/2\le f\le2Z$) decides it by comparing $f$ with $2q$.
--
--   **Formalization Note** The paper colours $G$ properly with four colours and assigns a distinct nonzero field element to each colour; the definition only records what the construction uses, nonzero elements distinct on adjacent vertices. The data used to build $H_G$ (field elements, orientation) for each graph is supplied by a rule, and instances and thresholds are encoded with the published bit-string codecs of `ContinuumCoulombHardness`.
-- source:
--   Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Section IV F 1, Eqs. (32)-(37), pp. 13-14; Eq. (39), p. 14; Section IV F 5, p. 16

import Mathlib
import Definitions.hex_04.hex_8e.Def_RedundancyFreeHam_Basic
import Definitions.hex_e6.hex_43.Def_ContinuumCoulombHardness

open Matrix
open OAI.ContinuumCoulomb OAI.ContinuumCoulomb.BinaryEncoding

namespace RedundancyFreeHam

/-!
# The anticommutation-glass Hamiltonian `H_G` of a graph and its partition function `Z_{n,G}`

arXiv:2610.03697v1, Section IV F 1, Eqs. (32)–(37), pp. 13–14; MAXCUT, Eq. (39), p. 14;
the reduction, Section IV F 5, p. 16.

* Block size `n = 4^s`; the qubits and generators of a block are labelled by the field
  `F = F_{4^s} = GaloisField 2 (2s)` (`GF s`).
* `A_α(x, y) = δ_{xy} + tr_F(α x y)` (Eq. (34)), with `tr_F` the field trace to `F_2`.
* A graph `G` on `Fin N`, a field element `α v ≠ 0` per vertex with `α u ≠ α v` on adjacent vertices
  (the paper takes a proper 4-colouring and a distinct nonzero element per colour), and an
  orientation `ori` (exactly one of `ori u v`, `ori v u` holds on every edge).
* Qubits: `n` block qubits `(v, x)` per vertex and `n` ancillas `(e, x)` per oriented edge
  `e = (u, v)`. Terms (Eqs. (32)–(33)): `−X_{v,i}`, `−D_{v,i}` with
  `D_{v,i} = ∏_j Z_{v,j}^{A_v(i,j)}`, and `−J̃ X_{u,i} D_{v,i} X_{c_e,i}`,
  `−J̃ D_{u,i} X_{v,i} Z_{c_e,i}` on each oriented edge, with `J̃ = t/b`.
* `β = b/√n` (Eq. (36)) and `Z_{n,G} = 2^{−n(N+M)} Tr e^{−βH_G}` (Eq. (37)): the trace is divided
  by the dimension of the full qubit space.
* `MAXCUT(G)` is the maximum number of edges cut by a two-colouring of the vertices.
* The computational problem behind Theorem 2: an instance is a graph on `Fin N` given by an edge
  list together with a positive binary rational threshold `q`; YES if `Z_{n,G} ≥ 4q`, NO if
  `Z_{n,G} < q`. A factor-two approximation `f` (`Z/2 ≤ f ≤ 2Z`) decides it by comparing `f`
  with `2q`.
-/

/-- The field `F_{4^s}` labelling the `n = 4^s` qubits and generators of a block. -/
abbrev GF (s : ℕ) := GaloisField 2 (2 * s)

noncomputable instance (s : ℕ) : Fintype (GF s) := Fintype.ofFinite _

noncomputable instance (s : ℕ) : DecidableEq (GF s) := Classical.decEq _

/-- `A_α(x, y) = δ_{xy} + tr_F(α x y)` over `F_2` (Eq. (34)). -/
noncomputable def glassA {s : ℕ} (α x y : GF s) : ZMod 2 :=
  (if x = y then 1 else 0) + Algebra.trace (ZMod 2) (GF s) (α * x * y)

/-- The simple graph on `Fin N` whose edges are the pairs of the list (symmetrized; loops and
pairs out of range are dropped). -/
def graphOf (N : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel (fun u v => (u.val, v.val) ∈ E)

/-- Oriented edges of `G` under the orientation `ori`. -/
abbrev GEdge {N : ℕ} (G : SimpleGraph (Fin N)) (ori : Fin N → Fin N → Bool) :=
  {p : Fin N × Fin N // G.Adj p.1 p.2 ∧ ori p.1 p.2 = true}

noncomputable instance {N : ℕ} (G : SimpleGraph (Fin N)) (ori : Fin N → Fin N → Bool) :
    Fintype (GEdge G ori) := Fintype.ofFinite _

/-- Physical qubits of `H_G`: block qubits `(v, x)` and edge ancillas `(e, x)`. -/
abbrev GQubit {N : ℕ} (G : SimpleGraph (Fin N)) (ori : Fin N → Fin N → Bool) (s : ℕ) :=
  (Fin N × GF s) ⊕ (GEdge G ori × GF s)

/-- Terms of `H_G`: `X_{v,i}`, `D_{v,i}`, the `(X,Z)` edge term and the `(Z,X)` edge term. -/
abbrev GTerm {N : ℕ} (G : SimpleGraph (Fin N)) (ori : Fin N → Fin N → Bool) (s : ℕ) :=
  (Fin N × GF s) ⊕ (Fin N × GF s) ⊕ (GEdge G ori × GF s) ⊕ (GEdge G ori × GF s)

noncomputable instance {N : ℕ} (G : SimpleGraph (Fin N)) (ori : Fin N → Fin N → Bool) (s : ℕ) :
    DecidableEq (GTerm G ori s) := Classical.decEq _

noncomputable instance {N : ℕ} (G : SimpleGraph (Fin N)) (ori : Fin N → Fin N → Bool) (s : ℕ) :
    DecidableEq (GQubit G ori s) := Classical.decEq _

/-- The Pauli string of each term of `H_G` (Eqs. (32)–(33)). For an oriented edge `e = (u, v)`:
`X_{u,i} D_{v,i} X_{c_e,i}` and `D_{u,i} X_{v,i} Z_{c_e,i}`. -/
noncomputable def glassString {N s : ℕ} {G : SimpleGraph (Fin N)} {ori : Fin N → Fin N → Bool}
    (α : Fin N → GF s) : GTerm G ori s → GQubit G ori s → Fin 4
  | Sum.inl (v, i), Sum.inl (w, j) => if w = v ∧ j = i then 1 else 0
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (Sum.inl (v, i)), Sum.inl (w, j) => if w = v ∧ glassA (α v) i j = 1 then 3 else 0
  | Sum.inr (Sum.inl _), Sum.inr _ => 0
  | Sum.inr (Sum.inr (Sum.inl (e, i))), Sum.inl (w, j) =>
      if w = e.1.1 ∧ j = i then 1 else if w = e.1.2 ∧ glassA (α e.1.2) i j = 1 then 3 else 0
  | Sum.inr (Sum.inr (Sum.inl (e, i))), Sum.inr (e', j) => if e' = e ∧ j = i then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (e, i))), Sum.inl (w, j) =>
      if w = e.1.1 ∧ glassA (α e.1.1) i j = 1 then 3 else if w = e.1.2 ∧ j = i then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (e, i))), Sum.inr (e', j) => if e' = e ∧ j = i then 3 else 0

/-- Coefficients of `H_G`: `−1` on the onsite terms, `−J̃ = −t/b` on the edge terms. -/
noncomputable def glassCoeff {N s : ℕ} {G : SimpleGraph (Fin N)} {ori : Fin N → Fin N → Bool}
    (t b : ℕ) : GTerm G ori s → ℝ
  | Sum.inl _ => -1
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr _) => -((t : ℝ) / b)

/-- The anticommutation-glass Hamiltonian `H_G = Σ_v H_v + Σ_e V_e` (Eq. (33)). -/
noncomputable def glassHam {N : ℕ} (s t b : ℕ) (G : SimpleGraph (Fin N))
    (α : Fin N → GF s) (ori : Fin N → Fin N → Bool) :
    Matrix (QBasis (GQubit G ori s)) (QBasis (GQubit G ori s)) ℂ :=
  hamiltonian (glassCoeff t b) (fun T => pauliString (glassString α T))

/-- Inverse temperature `β = b/√n` with `n = 4^s` (Eq. (36)). -/
noncomputable def glassBeta (s b : ℕ) : ℝ := (b : ℝ) / Real.sqrt ((4 : ℝ) ^ s)

/-- The normalized partition function `Z_{n,G} = 2^{−n(N+M)} Tr e^{−βH_G}` (Eq. (37)). -/
noncomputable def glassZ {N : ℕ} (s t b : ℕ) (G : SimpleGraph (Fin N)) (α : Fin N → GF s)
    (ori : Fin N → Fin N → Bool) : ℝ :=
  ((Fintype.card (QBasis (GQubit G ori s)) : ℝ))⁻¹ *
    (NormedSpace.exp (-((glassBeta s b : ℝ) : ℂ) • glassHam s t b G α ori)).trace.re

/-- Admissible data for `H_G`: nonzero field elements, distinct on adjacent vertices, and an
orientation choosing exactly one direction of every edge. -/
def GlassAdmissible {N s : ℕ} (G : SimpleGraph (Fin N)) (α : Fin N → GF s)
    (ori : Fin N → Fin N → Bool) : Prop :=
  (∀ v, α v ≠ 0) ∧ (∀ u v, G.Adj u v → α u ≠ α v) ∧ (∀ u v, G.Adj u v → ori u v = !ori v u)

open Classical in
/-- `G` is cubic: every vertex has degree three. -/
def IsCubic {N : ℕ} (G : SimpleGraph (Fin N)) : Prop := ∀ v, G.degree v = 3

open Classical in
/-- `G` has maximum degree at most three. -/
def MaxDegLeThree {N : ℕ} (G : SimpleGraph (Fin N)) : Prop := ∀ v, G.degree v ≤ 3

open Classical in
/-- `MAXCUT(G)`: the maximum, over two-colourings `σ`, of the number of edges with differently
coloured endpoints (ordered adjacent pairs are counted and halved). -/
noncomputable def maxCut {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ :=
  Finset.univ.sup (fun σ : Fin N → Bool =>
    (Finset.univ.filter (fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2)).card / 2)

/-- Instances of the Theorem 2 problem: `((N, edge list), q)`. -/
abbrev CutInstance := (ℕ × List (ℕ × ℕ)) × BinaryRational

/-- Binary encoding of instances. -/
def cutCodec : Codec CutInstance :=
  pair (pair natural (list (pair natural natural))) binaryRationalCodec

/-- A valid instance: every listed endpoint is `< N` and the graph is simple cubic. -/
def ValidCubic (x : CutInstance) : Prop :=
  (∀ p ∈ x.1.2, p.1 < x.1.1 ∧ p.2 < x.1.1) ∧ IsCubic (graphOf x.1.1 x.1.2)

/-- A rule choosing, for each graph, the field elements and the orientation used to build `H_G`
(the paper's greedy colouring and an arbitrary orientation). -/
abbrev GlassRule (s : ℕ) := (N : ℕ) → SimpleGraph (Fin N) → (Fin N → GF s) × (Fin N → Fin N → Bool)

/-- The rule is admissible on every cubic graph. -/
def GlassRule.Admissible {s : ℕ} (ρ : GlassRule s) : Prop :=
  ∀ N (G : SimpleGraph (Fin N)), IsCubic G → GlassAdmissible G (ρ N G).1 (ρ N G).2

/-- `Z_{n,G}` of an instance under a rule. -/
noncomputable def ruleZ {s : ℕ} (t b : ℕ) (ρ : GlassRule s) (x : CutInstance) : ℝ :=
  glassZ s t b (graphOf x.1.1 x.1.2) (ρ x.1.1 (graphOf x.1.1 x.1.2)).1
    (ρ x.1.1 (graphOf x.1.1 x.1.2)).2

/-- The factor-two gap problem for `Z_{n,G}`: YES if `Z_{n,G} ≥ 4q`, NO if `Z_{n,G} < q`, on valid
cubic instances with `q > 0`. -/
noncomputable def glassPromise (s t b : ℕ) (ρ : GlassRule s) : PromiseProblem CutInstance where
  yes := {x | ValidCubic x ∧ 0 < (x.2.value : ℝ) ∧ 4 * (x.2.value : ℝ) ≤ ruleZ t b ρ x}
  no := {x | ValidCubic x ∧ 0 < (x.2.value : ℝ) ∧ ruleZ t b ρ x < (x.2.value : ℝ)}
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hq, hy⟩ ⟨_, _, hn⟩
    linarith

end RedundancyFreeHam


