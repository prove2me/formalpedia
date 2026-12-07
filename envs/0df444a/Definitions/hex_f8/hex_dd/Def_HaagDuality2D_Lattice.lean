-- Prove2me | Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
-- name    : HaagDuality2D_Lattice
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:24.50226+00:00
-- url     : https://prove2.me/theorems/f8dd7d18-a929-5318-995d-667546336a96
-- title:
--   Lattice geometry: edges, comb-like regions, plaquettes, boundary order, cones, cone-like regions, coarse lattice
-- statement:
--   Sites are points of $\mathbb Z^2$. Edges join nearest neighbours and are oriented from right to left and from top to bottom (Section 3.4). For a finite $\Lambda\subset\mathbb Z^2$ (Definitions 3.4.1): $\partial^{\to}\Lambda$ are the edges with only their head in $\Lambda$, $\partial^{\leftarrow}\Lambda$ those with only their tail in $\Lambda$, $\partial\Lambda=\partial^{\leftarrow}\Lambda\cup\partial^{\to}\Lambda$, and $\Lambda^\circ$ the edges with both endpoints in $\Lambda$. At a site the four edges are listed anticlockwise: left, bottom (tails at the site), right, top (heads at the site).
--
--   A **row** is a non-empty set $\{i,\dots,j\}\times\{k\}$, a **column** $\{i\}\times\{j,\dots,k\}$, a **segment** either (Definitions 3.4.2). A **comb-like region** (Definition 3.4.3) is built, for one of the four directions of growth, from a first segment by adding in each step segments in the next line, such that two segments of a step never form a segment together, each new segment is adjacent to exactly one segment of the previous step (its predecessor) and is at lattice distance at least $3$ from the other segments of the previous step. Lattice distance is the graph ($\ell^1$) distance.
--
--   A **plaquette** is $\{i,i+1\}\times\{j,j+1\}$; a **rectangle** is $\{i,\dots,j\}\times\{k,\dots,l\}$; $\Lambda_N=[-N,N]^2\cap\mathbb Z^2$. The **anticlockwise order of $\partial\Lambda$** (Eq. (80)) is an enumeration in which consecutive edges have consecutive dual segments, each dual segment oriented with $\Lambda$ on its left.
--
--   A **cone** is $\Lambda_{a,\theta,\varphi}=\{a+t(\cos\beta,\sin\beta):t>0,\ \beta\in(\theta-\varphi,\theta+\varphi)\}$ with $\varphi\in(0,\pi)$, and $e_\Lambda=(\cos\theta,\sin\theta)$ (Section 1). For $\Gamma\subset\mathbb R^2$, $\mathcal A_\Gamma$ refers to the lattice points $\Gamma\cap\mathbb Z^2$.
--
--   A **cone-like region** (Definition 4.1.1): from a point $a$ of the dual lattice $(\mathbb Z+\tfrac12)^2$ start a staircase path $L_1$ with steps $(l_1,0),(0,m_1),(l_2,0),\dots$ and a path $L_2$ with steps $(0,m'_1),(l'_1,0),\dots$, all steps in $2\mathbb Z^2\setminus\{0\}$ with non-zero steps of each kind of constant sign (Eq. (104)), meeting only at $a$; $\Gamma$ is the open region between them taken counterclockwise from $L_1$ to $L_2$, and $\Gamma$ is cone-like if $C_\kappa\subseteq\Gamma\subseteq C_{\kappa'}$ for two cones.
--
--   The **coarse-grained lattice** (Eq. (115)) has the blocks $\{2i,2i+1\}\times\{2j,2j+1\}$ as sites, the block being the coarse site $(i,j)$.
--
--   **Formalization Note** The comb-like construction is written for growth direction $(0,1)$ and transported by the four lattice isometries. The region between $L_1$ and $L_2$ is the connected component of $\mathbb R^2\setminus(L_1\cup L_2)$ containing the point $a+\tfrac14(d+d^\perp)$, $d$ the first step direction of $L_1$. Two printed details are repaired: Definition 4.1.1 asks $L_1\cap L_2=\emptyset$, read as $L_1\cap L_2=\{a\}$ since both paths start at $a$; Eq. (105) prints $C_{\kappa'}\subseteq\Gamma\subseteq C_{\kappa'}$, corrected to $C_\kappa\subseteq\Gamma\subseteq C_{\kappa'}$ as in the figure on p. 39. The boundary enumeration used in definitions is a chosen one (`Classical.epsilon`); its existence for comb-like regions is Remark 3.4.5.
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 4, 19-21, 25, 39, 42, Section 1 (cones), Definitions 3.4.1–3.4.3, Eq. (80), Definition 4.1.1, Eq. (115)

import Mathlib

noncomputable section

namespace HaagDuality2D

/-! # Lattice geometry (arXiv:2509.23734v2, Sections 1, 3.4, 4.1)

Sites of `ℤ²`, oriented nearest-neighbour edges (Section 3.4: right to left and top to
bottom), the boundary and interior edge sets of Definitions 3.4.1, rows, columns, segments and
comb-like regions (Definitions 3.4.2–3.4.3), plaquettes and rectangles, the anticlockwise
order of the boundary edges used in Eq. (80), cones (Section 1), cone-like regions
(Definition 4.1.1) and the 2 × 2 coarse-grained lattice (Section 4.1, Eq. (115)).
-/

/-- A site of the lattice `ℤ²`. -/
abbrev Site := ℤ × ℤ

/-- An oriented edge, written `(tail, head)`. -/
abbrev Edge := Site × Site

/-- The four edges at a site, in the anticlockwise order of Eq. (73):
`0` = left, `1` = bottom, `2` = right, `3` = top. -/
abbrev Dir := Fin 4

/-- Section 3.4: edges are oriented from right to left and from top to bottom. The edge of `x`
in direction `d`: left `(x, x - (1,0))`, bottom `(x, x - (0,1))`, right `(x + (1,0), x)`,
top `(x + (0,1), x)`. Left and bottom edges have their tail at `x` (`∂←{x}`), right and top
edges have their head at `x` (`∂→{x}`). -/
def siteEdge (x : Site) (d : Dir) : Edge :=
  match d with
  | 0 => (x, x - (1, 0))
  | 1 => (x, x - (0, 1))
  | 2 => (x + (1, 0), x)
  | 3 => (x + (0, 1), x)

/-- The direction of the edge `e` seen from its head (`2` = right for a horizontal edge,
`3` = top for a vertical edge). -/
def headDir (e : Edge) : Dir := if e.1 = e.2 + (1, 0) then 2 else 3

/-- The direction of the edge `e` seen from its tail (`0` = left for a horizontal edge,
`1` = bottom for a vertical edge). -/
def tailDir (e : Edge) : Dir := if e.1 = e.2 + (1, 0) then 0 else 1

section Finite

variable (Λ : Finset Site)

/-- Definitions 3.4.1 (1): `∂→Λ`, the edges with only their head in `Λ`. -/
def bdryIn : Finset Edge :=
  ((Λ ×ˢ ({2, 3} : Finset Dir)).image fun p => siteEdge p.1 p.2).filter fun e => e.1 ∉ Λ

/-- Definitions 3.4.1 (1): `∂←Λ`, the edges with only their tail in `Λ`. -/
def bdryOut : Finset Edge :=
  ((Λ ×ˢ ({0, 1} : Finset Dir)).image fun p => siteEdge p.1 p.2).filter fun e => e.2 ∉ Λ

/-- Definitions 3.4.1 (2): `∂Λ = ∂←Λ ∪ ∂→Λ`. -/
def bdry : Finset Edge := bdryOut Λ ∪ bdryIn Λ

/-- Definitions 3.4.1 (3): `Λ°`, the edges with both endpoints in `Λ`. -/
def interior : Finset Edge :=
  ((Λ ×ˢ ({2, 3} : Finset Dir)).image fun p => siteEdge p.1 p.2).filter fun e => e.1 ∈ Λ

end Finite

/-- The `ℓ¹` (graph) distance on `ℤ²`. -/
def l1dist (p q : Site) : ℤ := |p.1 - q.1| + |p.2 - q.2|

/-- Definitions 3.4.2: a row `{i, …, j} × {k}` (non-empty). -/
def IsRow (S : Set Site) : Prop :=
  ∃ i j k : ℤ, i ≤ j ∧ S = Set.Icc i j ×ˢ {k}

/-- Definitions 3.4.2: a column `{i} × {j, …, k}` (non-empty). -/
def IsColumn (S : Set Site) : Prop :=
  ∃ i j k : ℤ, j ≤ k ∧ S = {i} ×ˢ Set.Icc j k

/-- Definitions 3.4.2: a segment is a row or a column. -/
def IsSegment (S : Set Site) : Prop := IsRow S ∨ IsColumn S

/-- Two sets of sites are adjacent if some site of one is a nearest neighbour of some site of
the other. -/
def Adjacent (S T : Set Site) : Prop := ∃ p ∈ S, ∃ q ∈ T, l1dist p q = 1

/-- Definition 3.4.3 (4): lattice distance at least three (graph distance on `ℤ²`). -/
def FarApart (S T : Set Site) : Prop := ∀ p ∈ S, ∀ q ∈ T, 3 ≤ l1dist p q

/-- Definition 3.4.3 with direction of growth `d = (0,1)` (bottom to top, all segments rows).
Steps are indexed from `0`: step `s` consists of the `ℓ s` rows `seg s 0, …, seg s (ℓ s - 1)`
in the line `ℤ × {k + s}`; step `0` is a single segment; for `s ≥ 1` the segments of step `s`
satisfy conditions (2)–(4) relative to step `s - 1`. -/
def IsUpComb (Λ : Set Site) : Prop :=
  ∃ (k : ℤ) (κ : ℕ) (ℓ : ℕ → ℕ) (seg : ℕ → ℕ → Set Site),
    1 ≤ κ ∧ ℓ 0 = 1 ∧
    (∀ s < κ, ∀ i < ℓ s, IsRow (seg s i) ∧ seg s i ⊆ {p | p.2 = k + s}) ∧
    (∀ s < κ, ∀ i < ℓ s, ∀ j < ℓ s, i ≠ j → ¬ IsSegment (seg s i ∪ seg s j)) ∧
    (∀ s, 1 ≤ s → s < κ → ∀ i < ℓ s,
      (∃! j, j < ℓ (s - 1) ∧ Adjacent (seg s i) (seg (s - 1) j)) ∧
      (∀ j < ℓ (s - 1), ¬ Adjacent (seg s i) (seg (s - 1) j) →
        FarApart (seg s i) (seg (s - 1) j))) ∧
    Λ = ⋃ s ∈ Finset.range κ, ⋃ i ∈ Finset.range (ℓ s), seg s i

/-- The lattice isometries turning the direction of growth `(0,1)` into each of the four
directions of Definition 3.4.3: `0` ↦ `(0,1)`, `1` ↦ `(0,-1)`, `2` ↦ `(1,0)`, `3` ↦ `(-1,0)`
(rows are sent to columns for the horizontal directions). -/
def growthMap : Fin 4 → Site → Site
  | 0 => fun p => p
  | 1 => fun p => (p.1, -p.2)
  | 2 => fun p => (p.2, p.1)
  | 3 => fun p => (-p.2, p.1)

/-- Definition 3.4.3: a comb-like region, constructible by the iterative procedure for one of
the four directions of growth. -/
def IsCombLike (Λ : Set Site) : Prop :=
  ∃ (r : Fin 4) (Λ' : Set Site), IsUpComb Λ' ∧ Λ = growthMap r '' Λ'

/-- A plaquette `{i, i+1} × {j, j+1}` with lower-left corner `x = (i, j)`. -/
def plaq (x : Site) : Finset Site := {x, x + (1, 0), x + (0, 1), x + (1, 1)}

/-- `X` is a plaquette. -/
def IsPlaquette (X : Finset Site) : Prop := ∃ x : Site, X = plaq x

/-- The lower-left corners of the plaquettes contained in `Λ`. -/
def plaqAnchors (Λ : Finset Site) : Finset Site := Λ.filter fun x => plaq x ⊆ Λ

/-- `Λ` is expressible as a union of plaquettes. -/
def IsUnionOfPlaquettes (Λ : Finset Site) : Prop :=
  ∀ x ∈ Λ, ∃ y : Site, plaq y ⊆ Λ ∧ x ∈ plaq y

/-- The rectangle `{i, …, j} × {k, …, l}`. -/
def rect (i j k l : ℤ) : Finset Site := Finset.Icc i j ×ˢ Finset.Icc k l

/-- A finite rectangular region `{i, …, j} × {k, …, l}` (non-empty). -/
def IsRectangle (Λ : Finset Site) : Prop :=
  ∃ i j k l : ℤ, i ≤ j ∧ k ≤ l ∧ Λ = rect i j k l

/-- The square `[-N, N]² ∩ ℤ²`. -/
def box (N : ℕ) : Finset Site := rect (-N) N (-N) N

/-! ## Anticlockwise order of the boundary edges (Eq. (80)) -/

/-- Rotation by `+90°`. -/
def rot90 (v : Site) : Site := (-v.2, v.1)

/-- For a boundary edge `e` of `Λ`, the dual segment crossing it, oriented so that `Λ` lies on
its left (anticlockwise traversal), in doubled coordinates: with `s` the endpoint in `Λ`,
`o` the other endpoint and `t = rot90 (o - s)`, it runs from `s + o - t` to `s + o + t`. -/
def dualStart (Λ : Finset Site) (e : Edge) : Site :=
  let s := if e.1 ∈ Λ then e.1 else e.2
  let o := if e.1 ∈ Λ then e.2 else e.1
  s + o - rot90 (o - s)

/-- End point of the oriented dual segment of a boundary edge (see `dualStart`). -/
def dualEnd (Λ : Finset Site) (e : Edge) : Site :=
  let s := if e.1 ∈ Λ then e.1 else e.2
  let o := if e.1 ∈ Λ then e.2 else e.1
  s + o + rot90 (o - s)

/-- A list enumerating `∂Λ` once each, in anticlockwise order along the boundary curve:
consecutive (cyclically) edges have consecutive dual segments. -/
def IsAnticlockwiseTraversal (Λ : Finset Site) (l : List Edge) : Prop :=
  l.Nodup ∧ l.toFinset = bdry Λ ∧
    ∀ (k : ℕ) (hk : k < l.length),
      dualEnd Λ (l.get ⟨k, hk⟩) =
        dualStart Λ (l.get ⟨(k + 1) % l.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)⟩)

/-- A chosen anticlockwise enumeration of `∂Λ` (Eq. (80); for a comb-like region the
boundary is a simple closed curve, Remark 3.4.5, and the starting edge is irrelevant for the
cocentral element `Ω`). -/
noncomputable def traversal (Λ : Finset Site) : List Edge :=
  Classical.epsilon (IsAnticlockwiseTraversal Λ)

/-! ## Cones and regions of the plane -/

/-- Section 1: the cone `Λ_{a,θ,φ} = {a + t (cos β, sin β) : t > 0, β ∈ (θ - φ, θ + φ)}`. -/
def cone (a : ℝ × ℝ) (θ φ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℝ, 0 < t ∧ ∃ β ∈ Set.Ioo (θ - φ) (θ + φ), p = a + t • (Real.cos β, Real.sin β)}

/-- Section 1: a cone, `Λ_{a,θ,φ}` with apex `a ∈ ℝ²`, `θ ∈ ℝ` and half-angle `φ ∈ (0, π)`. -/
def IsCone (C : Set (ℝ × ℝ)) : Prop :=
  ∃ (a : ℝ × ℝ) (θ φ : ℝ), 0 < φ ∧ φ < Real.pi ∧ C = cone a θ φ

/-- `e_Λ = (cos θ, sin θ)`. -/
noncomputable def coneDir (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- Section 1: for `Γ ⊂ ℝ²`, `A_Γ` is the algebra of the lattice points `Γ ∩ ℤ²`. -/
def latticePts (Γ : Set (ℝ × ℝ)) : Set Site := {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ Γ}

/-! ## Cone-like regions (Definition 4.1.1) -/

/-- The data of Definition 4.1.1: a point `a` and the step sequences `(l_i, m_i)`,
`(l'_i, m'_i)` (indexed from `0`). -/
structure StaircaseData where
  a : ℝ × ℝ
  l : ℕ → ℤ
  m : ℕ → ℤ
  l' : ℕ → ℤ
  m' : ℕ → ℤ

namespace StaircaseData

variable (D : StaircaseData)

/-- The `k`-th step of the first path `L₁`: `(l_0, 0), (0, m_0), (l_1, 0), (0, m_1), …`. -/
def step1 (k : ℕ) : ℝ × ℝ :=
  if k % 2 = 0 then ((D.l (k / 2) : ℝ), 0) else (0, (D.m (k / 2) : ℝ))

/-- The `k`-th step of the second path `L₂`: `(0, m'_0), (l'_0, 0), (0, m'_1), (l'_1, 0), …`. -/
def step2 (k : ℕ) : ℝ × ℝ :=
  if k % 2 = 0 then (0, (D.m' (k / 2) : ℝ)) else ((D.l' (k / 2) : ℝ), 0)

/-- Vertices of `L₁`. -/
def vert1 : ℕ → ℝ × ℝ
  | 0 => D.a
  | k + 1 => vert1 k + D.step1 k

/-- Vertices of `L₂`. -/
def vert2 : ℕ → ℝ × ℝ
  | 0 => D.a
  | k + 1 => vert2 k + D.step2 k

/-- The dual lattice path `L₁` starting from `a`. -/
def path1 : Set (ℝ × ℝ) := ⋃ k, segment ℝ (D.vert1 k) (D.vert1 (k + 1))

/-- The dual lattice path `L₂` starting from `a`. -/
def path2 : Set (ℝ × ℝ) := ⋃ k, segment ℝ (D.vert2 k) (D.vert2 (k + 1))

/-- The conditions of Definition 4.1.1: `a` is a point of the dual lattice `(ℤ + 1/2)²`; all
steps lie in `2ℤ² \ {(0,0)}`; Eq. (104) (non-zero steps of each kind have constant sign); and
the two paths meet only at their common starting point `a`. -/
def Valid : Prop :=
  (∃ u v : ℤ, D.a = ((u : ℝ) + 1 / 2, (v : ℝ) + 1 / 2)) ∧
  (∀ i, Even (D.l i) ∧ Even (D.m i) ∧ Even (D.l' i) ∧ Even (D.m' i)) ∧
  (∀ i, (D.l i, D.m i) ≠ (0, 0) ∧ (D.l' i, D.m' i) ≠ (0, 0)) ∧
  (∀ i j, D.l i ≠ 0 → D.l j ≠ 0 → Int.sign (D.l i) = Int.sign (D.l j)) ∧
  (∀ i j, D.m i ≠ 0 → D.m j ≠ 0 → Int.sign (D.m i) = Int.sign (D.m j)) ∧
  (∀ i j, D.l' i ≠ 0 → D.l' j ≠ 0 → Int.sign (D.l' i) = Int.sign (D.l' j)) ∧
  (∀ i j, D.m' i ≠ 0 → D.m' j ≠ 0 → Int.sign (D.m' i) = Int.sign (D.m' j)) ∧
  D.path1 ∩ D.path2 = {D.a}

/-- The unit direction in which `L₁` leaves `a`. -/
noncomputable def dir1 : ℝ × ℝ :=
  if D.l 0 ≠ 0 then ((Int.sign (D.l 0) : ℝ), 0) else (0, (Int.sign (D.m 0) : ℝ))

/-- A point just counterclockwise of `L₁` near `a` (at angle `45°` from the first step of
`L₁`); it lies in the open region swept counterclockwise from `L₁` to `L₂`. -/
noncomputable def basePoint : ℝ × ℝ :=
  D.a + (1 / 4 : ℝ) • (D.dir1 + (-(D.dir1).2, (D.dir1).1))

/-- Definition 4.1.1: the open region `Γ` between `L₁` and `L₂`, taken counterclockwise from
`L₁` to `L₂`: the connected component of `ℝ² \ (L₁ ∪ L₂)` containing `basePoint`. -/
def region : Set (ℝ × ℝ) := connectedComponentIn (D.path1 ∪ D.path2)ᶜ D.basePoint

end StaircaseData

/-- Definition 4.1.1: `Γ ⊂ ℝ²` is a cone-like region: it is the region of valid staircase data
and it is squeezed between two cones, `C_κ ⊆ Γ ⊆ C_{κ'}` (Eq. (105), with the misprinted
`C_{κ'} ⊆ Γ ⊆ C_{κ'}` corrected as in the figure on p. 39). -/
def IsConeLikeRegion (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ D : StaircaseData, D.Valid ∧ Γ = D.region ∧
    ∃ C C' : Set (ℝ × ℝ), IsCone C ∧ IsCone C' ∧ C ⊆ Γ ∧ Γ ⊆ C'

/-! ## The coarse-grained lattice (Section 4.1, Eq. (115)) -/

/-- The coarse site containing `z`: the block `{2i, 2i+1} × {2j, 2j+1}` is the coarse site
`(i, j)`. -/
def blockOf (z : Site) : Site := (z.1 / 2, z.2 / 2)

/-- For a region `Γ ⊂ ℝ²` of the coarse-grained lattice, the original sites of the blocks whose
coarse site lies in `Γ`. -/
def coarseLatticePts (Γ : Set (ℝ × ℝ)) : Set Site := {z | blockOf z ∈ latticePts Γ}

end HaagDuality2D

end


