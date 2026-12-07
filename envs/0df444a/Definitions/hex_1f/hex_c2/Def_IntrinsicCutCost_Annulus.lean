-- Prove2me | Definitions.hex_1f.hex_c2.Def_IntrinsicCutCost_Annulus
-- name    : IntrinsicCutCost_Annulus
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:20.126863+00:00
-- url     : https://prove2.me/theorems/1fc20b4e-d8e2-51ad-b5b3-d8768b7e7f2c
-- title:
--   The square-annulus surface code and its expanding presentation $G_L$
-- statement:
--   Fix $L\ge1$. The **square annulus** consists of the unit faces with lower-left corners $(i,j)\in\{0,\dots,3L-1\}^2\setminus\{L,\dots,2L-1\}^2$ together with their edges and vertices (eq. (C.6)); data qubits sit on the edges. The vertex check $A_v$ applies $X$ to the edges at $v$, the face check $B_f$ applies $Z$ around $f$. A vertex is **black** when $i+j$ is even; the check of the white vertex $w_0=(1,0)$ is removed. The original list consists of all other vertex checks and all face checks, with sign $+$.
--
--   Given a graph $E$ on the black vertices, ordered lexicographically, each black check is replaced by
--
--   $$
--   A'_j=A_j\prod_{i<j,\ ij\in E}A_i\qquad(\text{eq. }(C.7)),
--   $$
--
--   and $G_L(E)$ consists of these, the white vertex checks other than $A_{w_0}$, and all face checks. The **expander properties of Lemma C.1** are: maximum degree at most $32$ and $|N(S)|\ge|S|/4$ for every vertex set $S$ with $0<|S|\le m/2$, where $N(S)$ is the set of outside vertices with a neighbour in $S$.
--
--   These are the codes and presentations of Theorem 5.1 and Corollary 5.3.
--
--   **Formalization Note** Edges are encoded as (orientation, $i$, $j$): orientation $0$ is the horizontal edge from $(i,j)$ to $(i+1,j)$, orientation $1$ the vertical edge from $(i,j)$ to $(i,j+1)$. The paper fixes $E=E_m$, the lexicographically first graph found by the search of Lemma C.1; the definition accepts any graph $E$, and the theorems quantify over every $E$ with the Lemma C.1 properties.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Section 5.1, pp. 23-24; Appendix C.2, eqs. (C.6)-(C.7), pp. 49-50; Lemma C.1, p. 47

import Mathlib
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer

/-!
The square-annulus surface code and its expanding presentation `G_L`
(Chu, arXiv:2609.39705v2, Section 5.1, pp. 23-24; Appendix C.2, eqs. (C.6)-(C.7), pp. 49-50).

Faces are the unit squares with lower-left corners `(i, j) ∈ {0,…,3L−1}² ∖ {L,…,2L−1}²`; the
data qubits are the edges of these faces (`(0, i, j)` is the horizontal edge from `(i, j)` to
`(i+1, j)`, `(1, i, j)` the vertical edge from `(i, j)` to `(i, j+1)`), the vertices are the
corners of these faces.  `A_v` applies `X` to the edges at the vertex `v`, `B_f` applies `Z`
around the face `f`.  A vertex `(i, j)` is black when `i + j` is even; the white vertex
`w₀ = (1, 0)` has its check removed.  Given a graph `E` on the black vertices, the recombined
black checks are `A′_v = A_v ∏_{u <_lex v, uv ∈ E} A_u`; the list `G_L(E)` consists of these, the
white vertex checks other than `A_{w₀}`, and all face checks, all with sign `+`.
-/

noncomputable section

namespace IntrinsicCutCost

/-- `(i, j)` is the lower-left corner of a face of the square annulus of width `L`. -/
def annFace (L i j : ℕ) : Bool :=
  decide (i < 3 * L ∧ j < 3 * L ∧ ¬ (L ≤ i ∧ i < 2 * L ∧ L ≤ j ∧ j < 2 * L))

/-- The edge `e` (orientation, `i`, `j`) bounds some face of the annulus. -/
def annEdgeB (L : ℕ) (e : Fin 2 × Fin (3 * L + 1) × Fin (3 * L + 1)) : Bool :=
  let i := (e.2.1 : ℕ)
  let j := (e.2.2 : ℕ)
  if e.1 = 0 then annFace L i j || (decide (1 ≤ j) && annFace L i (j - 1))
  else annFace L i j || (decide (1 ≤ i) && annFace L (i - 1) j)

/-- Data qubits of the annulus code: the edges of the retained faces. -/
abbrev AnnQ (L : ℕ) := {e : Fin 2 × Fin (3 * L + 1) × Fin (3 * L + 1) // annEdgeB L e = true}

/-- `(i, j)` is a corner of some face of the annulus. -/
def annVertB (L i j : ℕ) : Bool :=
  annFace L i j || (decide (1 ≤ i) && annFace L (i - 1) j) ||
    (decide (1 ≤ j) && annFace L i (j - 1)) ||
    (decide (1 ≤ i ∧ 1 ≤ j) && annFace L (i - 1) (j - 1))

/-- Vertices of the annulus. -/
abbrev AnnV (L : ℕ) :=
  {v : Fin (3 * L + 1) × Fin (3 * L + 1) // annVertB L v.1 v.2 = true}

/-- Faces of the annulus. -/
abbrev AnnF (L : ℕ) := {f : Fin (3 * L) × Fin (3 * L) // annFace L f.1 f.2 = true}

/-- The edge `e` has the vertex `(a, b)` as an endpoint. -/
def annIncident {L : ℕ} (a b : ℕ) (e : AnnQ L) : Prop :=
  let i := (e.1.2.1 : ℕ)
  let j := (e.1.2.2 : ℕ)
  (i = a ∧ j = b) ∨ (if e.1.1 = 0 then (i + 1 = a ∧ j = b) else (i = a ∧ j + 1 = b))

/-- The edge `e` lies on the boundary of the face with lower-left corner `(a, b)`. -/
def annOnFace {L : ℕ} (a b : ℕ) (e : AnnQ L) : Prop :=
  let i := (e.1.2.1 : ℕ)
  let j := (e.1.2.2 : ℕ)
  if e.1.1 = 0 then i = a ∧ (j = b ∨ j = b + 1) else j = b ∧ (i = a ∨ i = a + 1)

/-- Binary vector of the vertex check `A_v` (X on the incident edges). -/
def vertexBin {L : ℕ} (v : AnnV L) : BinVec (AnnQ L) := fun x => by
  classical
  exact if x.2 = 0 ∧ annIncident (v.1.1 : ℕ) (v.1.2 : ℕ) x.1 then 1 else 0

/-- Binary vector of the face check `B_f` (Z around the face). -/
def faceBin {L : ℕ} (f : AnnF L) : BinVec (AnnQ L) := fun x => by
  classical
  exact if x.2 = 1 ∧ annOnFace (f.1.1 : ℕ) (f.1.2 : ℕ) x.1 then 1 else 0

/-- A vertex is black when `i + j` is even. -/
abbrev IsBlack {L : ℕ} (v : AnnV L) : Prop := ((v.1.1 : ℕ) + (v.1.2 : ℕ)) % 2 = 0

/-- The vertex is the removed white vertex `w₀ = (1, 0)`. -/
abbrev IsW0 {L : ℕ} (v : AnnV L) : Prop := (v.1.1 : ℕ) = 1 ∧ (v.1.2 : ℕ) = 0

/-- Black vertices. -/
abbrev AnnBlack (L : ℕ) := {v : AnnV L // IsBlack v}

/-- Retained vertex checks of the original list: every vertex except `w₀`. -/
abbrev AnnVRet (L : ℕ) := {v : AnnV L // ¬ IsW0 v}

/-- White vertices other than `w₀`. -/
abbrev AnnWhiteRet (L : ℕ) := {v : AnnV L // ¬ IsBlack v ∧ ¬ IsW0 v}

/-- The original check list of the annulus code with `A_{w₀}` removed: vertex checks `A_v`
(`v ≠ w₀`) and face checks `B_f`, all with sign `+`. -/
def annOrig (L : ℕ) : PauliList (AnnQ L) where
  r := Fintype.card (AnnVRet L ⊕ AnnF L)
  bin := fun j => match (Fintype.equivFin (AnnVRet L ⊕ AnnF L)).symm j with
    | Sum.inl v => vertexBin v.1
    | Sum.inr f => faceBin f
  sign := fun _ => 0

/-- Lexicographic order on vertex coordinates. -/
def LexLt {L : ℕ} (u v : AnnV L) : Prop :=
  (u.1.1 : ℕ) < v.1.1 ∨ ((u.1.1 : ℕ) = v.1.1 ∧ (u.1.2 : ℕ) < v.1.2)

/-- The recombined black check `A′_v = A_v ∏_{u <_lex v, uv ∈ E} A_u` (eq. (C.7)). -/
def recombBin {L : ℕ} (E : SimpleGraph (AnnBlack L)) (v : AnnBlack L) : BinVec (AnnQ L) := by
  classical
  exact vertexBin v.1 +
    ∑ u ∈ Finset.univ.filter (fun u : AnnBlack L => LexLt u.1 v.1 ∧ E.Adj u v), vertexBin u.1

/-- The expanding presentation `G_L(E)`: recombined black checks, white vertex checks other than
`A_{w₀}`, and face checks, all with sign `+`. -/
def annList (L : ℕ) (E : SimpleGraph (AnnBlack L)) : PauliList (AnnQ L) where
  r := Fintype.card (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)
  bin := fun j => match (Fintype.equivFin (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)).symm j with
    | Sum.inl v => recombBin E v
    | Sum.inr (Sum.inl w) => vertexBin w.1
    | Sum.inr (Sum.inr f) => faceBin f
  sign := fun _ => 0

/-- Outer neighbourhood `N(S)`: vertices outside `S` with a neighbour in `S`. -/
def outNbhd {W : Type} [Fintype W] [DecidableEq W] (E : SimpleGraph W) (S : Finset W) :
    Finset W := by
  classical
  exact Finset.univ.filter fun v => v ∉ S ∧ ∃ u ∈ S, E.Adj u v

/-- The expander properties of Lemma C.1: maximum degree at most 32 and `|N(S)| ≥ |S|/4` for
every `S` with `0 < |S| ≤ m/2`. -/
def IsC1Expander {W : Type} [Fintype W] [DecidableEq W] (E : SimpleGraph W) : Prop := by
  classical
  exact (∀ v, (Finset.univ.filter (E.Adj v)).card ≤ 32) ∧
    ∀ S : Finset W, 0 < S.card → (S.card : ℝ) ≤ Fintype.card W / 2 →
      (S.card : ℝ) / 4 ≤ (outNbhd E S).card

end IntrinsicCutCost

end


