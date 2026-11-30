-- Prove2me | Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs
-- name    : ContiguousCake597_Approximate_MEMDefs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:20:02.567854+00:00
-- url     : https://prove2.me/theorems/105ea089-f1b1-54fb-93dc-9ad0d5b387c8
-- title:
--   Directed Sperner path-following on the Kuhn triangulation (membership objects)
-- statement:
--   This file contains the combinatorial objects behind the PPAD membership of $\varepsilon$-envy-free contiguous cake cutting (binary precision). Membership is proved by directed Sperner path-following on the Kuhn triangulation of the order simplex.
--
--   **Order simplex and rooms.** Fix $d$ (there are $n=d+1$ agents) and a resolution $M\ge1$. The order simplex is
--   $$\Delta=\{y\in\mathbb N^d:\ y_0\le y_1\le\dots\le y_{d-1}\le M\},$$
--   where $y$ lists the cut positions scaled by $M$. Piece $j$ of $y$ is the interval $[\mathrm{cut}_j/M,\mathrm{cut}_{j+1}/M]$, with $\mathrm{cut}_0=0$, $\mathrm{cut}_j=y_{j-1}$ and $\mathrm{cut}_{d+1}=M$.
--
--   A *room* $R=\langle k,x,\pi\rangle$ is a $k$-dimensional Kuhn simplex. Its vertices are $x,\ x+e_{\pi(0)},\ \dots$, where step $t$ increments coordinate $\pi(t)$.
--
--   **Doors and orientation.** A labeling assigns to each grid point a label in $\{0,\dots,d\}$. A door is a facet whose labels are exactly $0,\dots,k-1$. Each door carries an orientation parity: the inversions of $\pi$, plus the facet index, plus the inversions of the facet labels, taken mod 2. Moving through a door leads to a neighbouring room, which is a pivot, a lift to level $k+1$ (`up`), or a descent to level $k-1$. From these moves we define partial successor and predecessor maps on rooms. The path starts at the room $R_0=\langle0,(M,\dots,M),\mathrm{id}\rangle$. A room is *complete* if it is $d$-dimensional and fully labeled.
--
--   **Cake labeling.** For cake data $D$ with step densities, the label of a grid point $y$ is computed as follows:
--   1. The owner is $\big(\sum_i y_i\big)\bmod (d+1)$.
--   2. The label is the smallest index of a piece of maximal value for the owner.
--
--   The value of an interval is computed exactly over $\mathbb Q$ by `valueQ`. A complete room yields the cuts of its vertex $0$, divided by $M$. Each agent receives the label of the vertex it owns.
--
--   **Bit-level encoding.** The field width is $W=2|s|+4$ and the resolution is $M=2^{2|s|+3}$ for an input string $s$. A room is encoded in fixed width as a flag bit followed by $k$, the coordinates of $x$ and the values of $\pi$, each in $W$ bits. `ValidBin` describes valid binary-precision instances.
--
--   **Formalization Note** These are auxiliary definitions for the reduction `cake_binary_reduces_eol`. They are not definitions of the source paper, which cites the membership result.
-- source:
--   Kawase–Roy–Sanpui, STOC 2027 #597, §2 (membership in PPAD is cited); construction: Kuhn triangulation of the order simplex with owner labeling (Su 1999, Rental harmony; Deng–Qi–Saberi 2012, Algorithmic solutions for envy-free cake cutting, §3)

import Mathlib
import Definitions.hex_5d.hex_35.Def_ContiguousCake597_Approximate_Search
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine


namespace ContiguousCake597.Approximate.MEM
open Equiv

/-- A room: level `k`, base point `x`, permutation `π` (coordinate `π t` is incremented at step `t`). -/
structure Room (d : ℕ) where
  k : ℕ
  x : Fin d → ℕ
  π : Equiv.Perm (Fin d)

variable {d : ℕ}

/-- Vertex `j` of the Kuhn simplex: coordinates `π 0, …, π (j-1)` incremented by one. -/
def Room.vert (R : Room d) (j : ℕ) (i : Fin d) : ℕ :=
  R.x i + if (R.π.symm i).val < j then 1 else 0

/-- The order simplex. -/
def InDelta (M : ℕ) (y : Fin d → ℕ) : Prop := Monotone y ∧ ∀ i, y i ≤ M

/-- Cut `j` (j = 0..d+1) of a grid point: `0, y 0, …, y (d-1), M`. Piece `j` is `[cut j, cut (j+1)]`. -/
def cut (M : ℕ) (y : Fin d → ℕ) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ d then y ⟨j - 1, by omega⟩ else if j = 0 then 0 else M

/-- Sperner boundary condition on `Δ`: labels are pieces `≤ d`, never an empty piece. -/
def Boundary (M : ℕ) (lab : (Fin d → ℕ) → ℕ) : Prop :=
  ∀ y, InDelta M y → lab y ≤ d ∧ ∀ j ≤ d, cut M y j = cut M y (j+1) → lab y ≠ j

def Room.labels (lab : (Fin d → ℕ) → ℕ) (R : Room d) : List ℕ :=
  (List.range (R.k+1)).map fun j => lab (R.vert j)

def Room.Valid (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (R : Room d) : Prop :=
  R.k ≤ d ∧ (∀ i : Fin d, R.k ≤ i.val → R.x i = M ∧ R.π i = i) ∧
    (∀ j ≤ R.k, InDelta M (R.vert j)) ∧ ∀ c < R.k, c ∈ R.labels lab

def Room.Complete (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (R : Room d) : Prop :=
  R.Valid M lab ∧ R.k = d ∧ ∀ c ≤ d, c ∈ R.labels lab

/-- Kuhn pivot across facet `j` (drop vertex `j`) inside level `R.k`. -/
def Room.nbr (R : Room d) (j : ℕ) : Room d :=
  if h : 1 ≤ R.k ∧ R.k ≤ d then
    if j = 0 then
      { k := R.k
        x := Function.update R.x (R.π ⟨0, by omega⟩) (R.x (R.π ⟨0, by omega⟩) + 1)
        π := R.π * Fin.cycleRange ⟨R.k - 1, by omega⟩ }
    else if j = R.k then
      { k := R.k
        x := Function.update R.x (R.π ⟨R.k - 1, by omega⟩) (R.x (R.π ⟨R.k - 1, by omega⟩) - 1)
        π := R.π * (Fin.cycleRange ⟨R.k - 1, by omega⟩)⁻¹ }
    else if hj : j < R.k then
      { R with π := R.π * Equiv.swap ⟨j - 1, by omega⟩ ⟨j, by omega⟩ }
    else R
  else R

/-- Move up from a complete level-`k` room (`k < d`) to the level-`k+1` room having it as facet 0. -/
def Room.up (M : ℕ) (R : Room d) : Room d :=
  if h : R.k < d then
    { k := R.k + 1
      x := Function.update R.x ⟨R.k, h⟩ (M - 1)
      π := R.π * (Fin.cycleRange ⟨R.k, h⟩)⁻¹ }
  else R

/-- Number of inversions of a list. -/
def inv (l : List ℕ) : ℕ :=
  ((List.range l.length).flatMap fun a => (List.range l.length).map fun b => (a, b)).countP
    fun ab => decide (ab.1 < ab.2 ∧ l.getD ab.2 0 < l.getD ab.1 0)

def Room.permList (R : Room d) : List ℕ := (List.finRange d).map fun t => (R.π t).val

/-- Labels of facet `j` (vertices `0..k` except `j`, in order). -/
def Room.facetLabels (lab : (Fin d → ℕ) → ℕ) (R : Room d) (j : ℕ) : List ℕ :=
  ((List.range (R.k+1)).filter (· ≠ j)).map fun t => lab (R.vert t)

/-- Facet `j` is a door: its labels are exactly `0, …, k-1`. -/
def Room.IsDoor (lab : (Fin d → ℕ) → ℕ) (R : Room d) (j : ℕ) : Bool :=
  decide (j ≤ R.k) && decide ((R.facetLabels lab j).Perm (List.range R.k))

/-- Orientation parity of door `j`. -/
def Room.par (lab : (Fin d → ℕ) → ℕ) (R : Room d) (j : ℕ) : ℕ :=
  (inv R.permList + j + inv (R.facetLabels lab j)) % 2

/-- The room reached through door `j` (none: the fictitious door of the level-0 room). -/
def Room.target (M : ℕ) (R : Room d) (j : ℕ) : Option (Room d) :=
  if h : R.k = 0 then none
  else if hk : R.k ≤ d then
    if j = 0 ∧ R.π ⟨0, by omega⟩ = ⟨R.k - 1, by omega⟩ ∧ R.x ⟨R.k - 1, by omega⟩ + 1 = M then
      some { R.nbr 0 with k := R.k - 1 }
    else some (R.nbr j)
  else none

/-- Position of the vertex carrying label `k` (meaningful in complete rooms). -/
def Room.jstar (lab : (Fin d → ℕ) → ℕ) (R : Room d) : ℕ :=
  ((List.range (R.k+1)).filter fun j => lab (R.vert j) = R.k).headD 0

/-- All connections `(parity, target)`; parity 1 = outgoing, 0 = incoming. -/
def Room.conns (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (R : Room d) : List (ℕ × Option (Room d)) :=
  ((List.range (R.k+1)).filter (R.IsDoor lab)).map (fun j => (R.par lab j, R.target M j)) ++
    (if R.k < d ∧ R.k ∈ R.labels lab then [(1 - R.par lab (R.jstar lab), some (R.up M))] else [])

def Room.succ (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (R : Room d) : Option (Room d) :=
  ((R.conns M lab).find? (fun c => c.1 = 1)).bind (·.2)

def Room.pred (M : ℕ) (lab : (Fin d → ℕ) → ℕ) (R : Room d) : Option (Room d) :=
  ((R.conns M lab).find? (fun c => c.1 = 0)).bind (·.2)

/-- The start room: level 0, the point `(M, …, M)` (all of the cake in piece 0). -/
def R0 (d M : ℕ) : Room d := ⟨0, fun _ => M, 1⟩

/-- Exact rational value of a step density on `[a, b]` (same formula as `StepDensity.value`). -/
def valueQ (dn : StepDensity) (a b : ℚ) : ℚ :=
  ((List.range dn.levels.length).map fun k =>
    (dn.levels[k]?.getD 0) * max 0 (min b (dn.knots[k+1]?.getD 0) - max a (dn.knots[k]?.getD 0))).sum

/-- Owner of a grid point: coordinate sum mod `d+1`. -/
def owner (y : Fin d → ℕ) : ℕ := (∑ i, y i) % (d+1)

/-- Value for agent `i` of piece `j` at grid point `y` (cuts scaled by `M`). -/
def pieceQ (D : CakeData) (M : ℕ) (i : ℕ) (y : Fin d → ℕ) (j : ℕ) : ℚ :=
  if h : i < D.n then
    valueQ (D.densities ⟨i, h⟩) ((cut M y j : ℚ) / M) ((cut M y (j+1) : ℚ) / M)
  else 0

/-- The label: the smallest piece of maximum value for the owner. -/
def cakeLab (D : CakeData) (M : ℕ) (y : Fin d → ℕ) : ℕ :=
  ((List.range (d+1)).filter fun j =>
    (List.range (d+1)).all fun j' => decide (pieceQ D M (owner y) y j' ≤ pieceQ D M (owner y) y j)).headD 0

/-- Max density level of a cake (a Lipschitz constant). -/
def maxLevel (D : CakeData) : ℚ :=
  ((List.finRange D.n).flatMap fun i => (D.densities i).levels).foldr max 0

/-- Vertex of a room owned by agent `i`. -/
def ownedVertex (R : Room d) (i : ℕ) : ℕ := (i + (d+1) - owner (R.vert 0) % (d+1)) % (d+1)

/-- The allocation read off a complete level-`d` room (`D.n = d+1`): cuts of vertex 0 divided by `M`,
agent `i` gets the label of the vertex it owns. -/
def roomCuts (M : ℕ) (R : Room d) (j : Fin (d+2)) : ℚ := (cut M (R.vert 0) j.val : ℚ) / M

def roomAssign (D : CakeData) (M : ℕ) (R : Room d) (i : ℕ) : ℕ :=
  cakeLab D M (R.vert (ownedVertex R i))


def pairEnc (s t : List Bool) : List (Option (Bool ⊕ Bool)) :=
  s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)

/-- Field width for an instance string `s`. -/
def Wof (s : List Bool) : ℕ := 2 * s.length + 4

/-- Grid resolution: `M = 2^(2|s|+3)`, so `4 · maxLevel D ≤ ε M` for every valid binary instance. -/
def Mof (s : List Bool) : ℕ := 2 ^ (2 * s.length + 3)

/-- `W`-bit little-endian binary representation (truncating). -/
def bitsW (W v : ℕ) : List Bool := (List.range W).map fun i => v.testBit i

/-- Encoding of a room with `d` cut coordinates in fixed width `W`: a flag bit `true`, then `k`,
the coordinates `x 0, …, x (d-1)`, then `π 0, …, π (d-1)`, each in `W` bits. -/
def encRoom (W : ℕ) {d : ℕ} (R : Room d) : List Bool :=
  true :: (bitsW W R.k ++ (List.finRange d).flatMap (fun i => bitsW W (R.x i)) ++
    (List.finRange d).flatMap (fun i => bitsW W (R.π i).val))

/-- Number of state bits for a room with `d` coordinates. -/
def nbits (W d : ℕ) : ℕ := 1 + W + 2 * d * W

/-- A valid binary-precision instance with `d+1` agents. -/
def ValidBin (s : List Bool) (D : CakeData) (p q : ℕ) : Prop :=
  D.Valid ∧ 0 < p ∧ 0 < q ∧ s = encInput .binary D p q


end ContiguousCake597.Approximate.MEM


