-- Prove2me | Definitions.hex_00.hex_1b.Def_ContiguousCake597_Approximate_HDTypes
-- name    : ContiguousCake597_Approximate_HDTypes
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:04:48.657938+00:00
-- url     : https://prove2.me/theorems/001b858f-a9f7-5ede-bfe2-14a8664329c2
-- title:
--   Types for the End-of-Line → threshold-game hardness chain
-- statement:
--   Basic objects of the hardness chain End-of-Line $\to$ 3D Sperner colouring $\to$ StrongSperner $\to$ Pure-Circuit network $\to$ threshold game.
--
--   1. **Line graphs.** A line graph on $\{0,\dots,V-1\}$ has partial successor and predecessor maps that are mutually inverse, have no self-loops, and give in- and out-degree at most one. An *endpoint* $w$ has exactly one of an in-edge and an out-edge, or is $w=0$ with no out-edge.
--   2. **3D coloured grids.** A colouring of $[0,L_0]\times[0,L_1]\times[0,L_2]$ uses colours $\{0,1,2,3\}$, where $0$ is red and $i+1$ pushes along $+e_i$. It satisfies the Sperner boundary rule: on a face $p_i=0$ the colour is $1+\max\{i:p_i=0\}$, and on the remaining faces $p_i=L_i$ it is red. A *panchromatic cube* is a unit cube whose $8$ corners carry all four colours.
--   3. **StrongSperner instances.** A labeling $\lambda:\prod_i[1,w_i]\to\{\pm1\}^N$ satisfies the boundary conditions $[\lambda(x)]_i=+1$ if $x_i=1$ and $[\lambda(x)]_i=-1$ if $x_i=w_i$. A solution is a list of in-box points, pairwise at $\ell_\infty$-distance at most $1$, that cover both labels in every coordinate.
--   4. **Kleene gate networks.** These are Pure-Circuit networks with gates one, NOT, COPY, NOR, AND, OR and PURIFY (a pair of nodes), interpreted in Kleene's three-valued logic with $\bot$ for garbage. The threshold decoding of a value $r$ is $0$ if $r\le\kappa$, $1$ if $r\ge 1-\kappa$, and $\bot$ otherwise.
--   5. **Unary decoding** of blocks of $M$ bits counts the ones in each block, reading $0$ as $1$.
--
--   **Formalization Note** These are auxiliary definitions of a formal proof of the cited hardness result, not definitions of the cake-cutting paper.
-- source:
--   Kawase–Roy–Sanpui STOC 2027 #597 §3 cites PPAD-hardness of threshold games (Deligkas–Fearnley–Hollender–Melissourgos, arXiv:2209.15149, Thm 4.23, via StrongSperner §3.1–3.2); this chain proves it directly from End-of-Line

import Mathlib
import Definitions.hex_7c.hex_6f.Def_HZTractability_IsThresholdSol
import Definitions.hex_04.hex_1a.Def_ConstrSOSP_Circuit
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_3f.hex_3c.Def_ConstrSOSP_Circuit_eval

namespace ContiguousCake597.Approximate.HD

/-! ## Line graphs (abstract End-of-Line graph on `{0, …, V-1}`) -/

/-- An abstract line graph on vertices `0 … V-1`: `nxt u = some v` encodes the edge `u → v`.
`prv` is its inverse. In-degree and out-degree are at most 1, and there are no self-loops. -/
structure LineGraph where
  V : ℕ
  nxt : ℕ → Option ℕ
  prv : ℕ → Option ℕ
  nxt_lt : ∀ u v, nxt u = some v → u < V ∧ v < V ∧ u ≠ v
  nxt_prv : ∀ u v, nxt u = some v ↔ prv v = some u

/-- `w` is an endpoint: exactly one of in-edge / out-edge, or `w = 0` with no out-edge. -/
def LineGraph.End (G : LineGraph) (w : ℕ) : Prop :=
  w < G.V ∧ ((w ≠ 0 ∧ ((G.nxt w).isSome ≠ (G.prv w).isSome)) ∨ (w = 0 ∧ G.nxt 0 = none))

/-! ## 3D coloured grids (Brouwer^f style): colour 0 = red, colour i+1 pushes along +e_i -/

structure ColInst where
  L : Fin 3 → ℕ
  col : (Fin 3 → ℕ) → Fin 4

/-- Boundary rule: if some `p i = 0`, the colour is `1 + max {i | p i = 0}`; otherwise if some
`p i = L i`, the colour is red. -/
def ColInst.Valid (C : ColInst) : Prop :=
  (∀ i, 1 ≤ C.L i) ∧
  ∀ p : Fin 3 → ℕ, (∀ i, p i ≤ C.L i) →
    ((∃ i, p i = 0) → ∃ i, p i = 0 ∧ (∀ j, p j = 0 → j ≤ i) ∧ (C.col p : ℕ) = i.val + 1) ∧
    ((∀ i, p i ≠ 0) → (∃ i, p i = C.L i) → C.col p = 0)

/-- A panchromatic unit cube with lower corner `p`. -/
def ColInst.PanCube (C : ColInst) (p : Fin 3 → ℕ) : Prop :=
  (∀ i, p i < C.L i) ∧ ∀ c : Fin 4, ∃ e : Fin 3 → Bool, C.col (fun i => p i + (e i).toNat) = c

/-! ## StrongSperner with per-dimension widths (label `true` = `+1`) -/

structure SSInst where
  N : ℕ
  w : Fin N → ℕ
  lab : (Fin N → ℕ) → Fin N → Bool

def SSInst.InBox (I : SSInst) (x : Fin I.N → ℕ) : Prop := ∀ i, 1 ≤ x i ∧ x i ≤ I.w i

def SSInst.Boundary (I : SSInst) : Prop :=
  (∀ i, 2 ≤ I.w i) ∧ ∀ x, I.InBox x → ∀ i,
    (x i = 1 → I.lab x i = true) ∧ (x i = I.w i → I.lab x i = false)

/-- A solution: in-box points, pairwise `ℓ∞ ≤ 1`, covering both labels in every dimension. -/
def SSInst.Sol (I : SSInst) (X : List (Fin I.N → ℕ)) : Prop :=
  (∀ x ∈ X, I.InBox x) ∧ (∀ x ∈ X, ∀ y ∈ X, ∀ i, x i ≤ y i + 1 ∧ y i ≤ x i + 1) ∧
  ∀ i (b : Bool), ∃ x ∈ X, I.lab x i = b

/-! ## Kleene gate networks (Pure-Circuit stage, implemented as a threshold graph) -/

/-- Gate defining node `k` = position in the list. `purA a` at position `k` must be followed by
`purB a` at `k+1`; together they form PURIFY(a) with outputs `k`, `k+1`. Inputs are arbitrary
earlier or later nodes (cycles allowed). -/
inductive KG where
  | one
  | not (a : ℕ)
  | copy (a : ℕ)
  | nor (a b : ℕ)
  | and (a b : ℕ)
  | or (a b : ℕ)
  | purA (a : ℕ)
  | purB (a : ℕ)
  deriving DecidableEq, Repr

/-- Kleene semantics (`none` = ⊥) of node `k` with gate `g` under the assignment `x`. -/
def KG.Sat (x : ℕ → Option Bool) (k : ℕ) : KG → Prop
  | .one => x k = some true
  | .not a => ∀ b, x a = some b → x k = some (!b)
  | .copy a => ∀ b, x a = some b → x k = some b
  | .nor a b => (x a = some false → x b = some false → x k = some true) ∧
      (x a = some true ∨ x b = some true → x k = some false)
  | .and a b => (x a = some true → x b = some true → x k = some true) ∧
      (x a = some false ∨ x b = some false → x k = some false)
  | .or a b => (x a = some false → x b = some false → x k = some false) ∧
      (x a = some true ∨ x b = some true → x k = some true)
  | .purA a => (∀ b, x a = some b → x k = some b ∧ x (k+1) = some b) ∧
      ((x k).isSome ∨ (x (k+1)).isSome)
  | .purB a => ∀ b, x a = some b → x k = some b

/-- Well-formed network: inputs in range, `nor` inputs distinct, PURIFY halves paired. -/
def KNetWF (gs : List KG) : Prop :=
  ∀ k (hk : k < gs.length), match gs[k] with
    | .one => True
    | .not a => a < gs.length
    | .copy a => a < gs.length
    | .nor a b => a < gs.length ∧ b < gs.length ∧ a ≠ b
    | .and a b => a < gs.length ∧ b < gs.length
    | .or a b => a < gs.length ∧ b < gs.length
    | .purA a => a < gs.length ∧ gs[k+1]? = some (.purB a)
    | .purB a => a < gs.length ∧ 1 ≤ k ∧ gs[k-1]? = some (.purA a)

def KSat (gs : List KG) (x : ℕ → Option Bool) : Prop :=
  ∀ k (hk : k < gs.length), KG.Sat x k gs[k]

/-- Threshold decoding of a value. -/
noncomputable def dec (κ : ℝ) (r : ℝ) : Option Bool :=
  if r ≤ κ then some false else if 1 - κ ≤ r then some true else none

/-- Unary decoding: number of `true`s in block `i`, where `0` is read as `1`. -/
def unaryDec (N M : ℕ) (bs : List Bool) : Fin N → ℕ :=
  fun i => max 1 (((bs.drop (i.val * M)).take M).count true)

end ContiguousCake597.Approximate.HD


