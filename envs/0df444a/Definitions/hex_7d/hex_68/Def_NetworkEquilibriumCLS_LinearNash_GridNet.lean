-- Prove2me | Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet
-- name    : NetworkEquilibriumCLS_LinearNash_GridNet
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:04:14.455095+00:00
-- url     : https://prove2.me/theorems/7d685b2d-9ff9-56ff-8436-e2ee60e9ffa6
-- title:
--   Grid congestion network of a network coordination game
-- statement:
--   The congestion network used to reduce binary network coordination games to linear network congestion games on directed acyclic graphs (Section 5, adapted from Ackermann, Röglin and Vöcking).
--
--   Let $G$ be a binary-action network coordination game with $N\ge1$ players. Action $a\in\{0,1\}$ of player $i$ is the label $r=2i+a$ ($0\le r<L=2N$), and labels $r,r'$ of different players $i<j$ carry the weight $w_{rr'}=1-A^{ij}_{ab}$ if $(i,j)$ is an edge and $0$ otherwise; $W_r=\sum_{r'}w_{rr'}$. With $D=4N(N+1)$, $K=8N^3$, $h_\rho=D(\rho+1)$, $F_r=rD$ for even $r$ and $F_r=0$ for odd $r$, $T=(L(L+1)+L)D$ and $G_c=T-F_c-c\,h_c$:
--
--   1. positions $(\rho,j)$ with $j\le\rho<L$ form a lower-triangular grid; each has two nodes. At a *shared* position (labels of different players) both entrances lead to a congestion edge of coefficient $w_{\rho j}$ whose end leads to both exits; at a *bridge* $(2i+1,2i)$ the horizontal and vertical routes are disjoint; at the diagonal the horizontal entrance turns down;
--   2. horizontal edges of row $\rho$ have coefficient $h_\rho/(K+1)$ and each carries $K$ auxiliary players whose unique path is that edge, so every original player pays at least $h_\rho$ on it; vertical edges have coefficient $0$;
--   3. player $i$ goes from its source, through a private source edge of coefficient $F_r+L-W_r$ into row $r\in\{2i,2i+1\}$, to its sink, through a private destination edge of coefficient $G_c$ from the bottom of column $c\in\{2i,2i+1\}$.
--
--   The canonical path of label $r$ follows row $r$ to the diagonal and then column $r$. It shares exactly one congestion edge with the canonical path of each label of another player. The constructed network is acyclic, has no parallel edges, and has $O(N^2)$ vertices and edges and $O(N^5)$ players. The definition also provides the decoder $x_i=$ probability of the canonical path of label $2i+1$, and the guaranteed per-edge cost `baseCost` used in the domination argument.
--
--   **Formalization Note** Edge slots are indexed uniformly as $e=k\cdot L^2+\rho L+j$ for five kinds $k$; invalid slots are isolated edges between private dummy vertices, which no player can use.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653, proof of Theorem 5.1, pp.14-16, Figure 2, Eq. (10); Ackermann, Röglin, Vöcking, JACM 55(6) 2008

import Mathlib
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

/-!
# The grid congestion network of Section 5 (adapted from Ackermann–Röglin–Vöcking)

Labels `r < L = 2N`; label `r` is action `r % 2` of coordination player `r / 2`.
Positions `(ρ, j)` with `j ≤ ρ < L` (lower triangle); each position has two nodes
`node ρ j 0`, `node ρ j 1`. A position is *diagonal* (`j = ρ`), a *bridge* (`j < ρ`, same player)
or *shared* (`j < ρ`, different players). Edge slots `e = kind * L² + ρ * L + j`:
* kind 0 — shared congestion edge at a shared position, coefficient `wgt ρ j`;
* kind 1 — horizontal edge `(ρ, j) → (ρ, j+1)` (`j + 1 ≤ ρ`), coefficient `hRow ρ / (K + 1)`;
* kind 2 — vertical edge `(ρ, j) → (ρ+1, j)` (`j ≤ ρ`, `ρ + 1 < L`), coefficient `0`;
* kind 3 — destination edge of label `j` (`ρ = L - 1`), coefficient `dstCost j`;
* kind 4 — source edge of label `ρ` (`j = 0`), coefficient `srcBase ρ + L - W_ρ`.
Invalid slots become isolated edges between private dummy vertices. Every horizontal edge carries
`K` auxiliary players whose unique path is that edge; other auxiliary slots have an empty path.
-/

namespace NetworkEquilibriumCLS.LinearNash.Grid

open Finset

/-- Number of action labels. -/
def L (N : ℕ) : ℕ := 2 * N
/-- The row gap `D`. -/
def Dc (N : ℕ) : ℕ := 4 * N * (N + 1)
/-- Number of auxiliary players per horizontal edge. -/
def Kc (N : ℕ) : ℕ := 8 * N ^ 3
/-- Constant cost of a horizontal edge in row `ρ`. -/
def hRow (N ρ : ℕ) : ℕ := Dc N * (ρ + 1)
/-- Base cost `F_r` of the source edge of label `r`. -/
def srcBase (N r : ℕ) : ℕ := if r % 2 = 0 then r * Dc N else 0
/-- The common canonical constant cost `T`. -/
def Tc (N : ℕ) : ℕ := (L N * (L N + 1) + L N) * Dc N
/-- Cost `G_c` of the destination edge of label `c`. -/
def dstCost (N c : ℕ) : ℕ := Tc N - srcBase N c - c * hRow N c

/-- Weight contributed when the lower-indexed player has label `r` and the other has `r'`. -/
def wUp {N : ℕ} (G : Coordination N) (r r' : ℕ) : ℚ :=
  if h : r / 2 < r' / 2 ∧ r' / 2 < N then
    (if G.edge ⟨r / 2, by omega⟩ ⟨r' / 2, h.2⟩ then
      1 - G.payoff ⟨r / 2, by omega⟩ ⟨r' / 2, h.2⟩ (decide (r % 2 = 1)) (decide (r' % 2 = 1))
    else 0)
  else 0

/-- Symmetric label weight `w_{r r'} = 1 - A^{ij}_{ab}` on edges of the coordination graph. -/
def wgt {N : ℕ} (G : Coordination N) (r r' : ℕ) : ℚ := wUp G r r' + wUp G r' r

/-- `W_r = ∑_{r'} w_{r r'}`. -/
def Wr {N : ℕ} (G : Coordination N) (r : ℕ) : ℚ := ∑ r' ∈ range (L N), wgt G r r'

def isShared (_N ρ j : ℕ) : Prop := j < ρ ∧ ρ / 2 ≠ j / 2
def isBridge (_N ρ j : ℕ) : Prop := j < ρ ∧ ρ / 2 = j / 2

instance (N ρ j : ℕ) : Decidable (isShared N ρ j) := by unfold isShared; infer_instance
instance (N ρ j : ℕ) : Decidable (isBridge N ρ j) := by unfold isBridge; infer_instance

/-- Number of edge slots. -/
def nE (N : ℕ) : ℕ := 5 * (L N * L N)
/-- Number of vertices: grid nodes, sources, sinks, dummy endpoints. -/
def nV (N : ℕ) : ℕ := 2 * (L N * L N) + 2 * N + 2 * nE N
/-- Number of players: originals and auxiliaries. -/
def nP (N : ℕ) : ℕ := N + L N * L N * Kc N

def node (N ρ j k : ℕ) : ℕ := 2 * (ρ * L N + j) + k
def sV (N i : ℕ) : ℕ := 2 * (L N * L N) + i
def tV (N i : ℕ) : ℕ := 2 * (L N * L N) + N + i
def dummy (N e k : ℕ) : ℕ := 2 * (L N * L N) + 2 * N + 2 * e + k

def hIn (N ρ j : ℕ) : ℕ := node N ρ j 0
def vIn (N ρ j : ℕ) : ℕ := if isBridge N ρ j then node N ρ j 1 else node N ρ j 0
def hOut (N ρ j : ℕ) : ℕ := if isBridge N ρ j then node N ρ j 0 else node N ρ j 1
def vOut (N ρ j : ℕ) : ℕ := if j = ρ then node N ρ j 0 else node N ρ j 1

/-- Slot decoding. -/
def kindOf (N e : ℕ) : ℕ := e / (L N * L N)
def rowOf (N e : ℕ) : ℕ := e % (L N * L N) / L N
def colOf (N e : ℕ) : ℕ := e % L N

/-- Slot index of kind `k` at position `(ρ, j)`. -/
def slot (N k ρ j : ℕ) : ℕ := k * (L N * L N) + ρ * L N + j

/-- Is slot `e` a real (non-dummy) edge? -/
def slotValid (N e : ℕ) : Prop :=
  let k := kindOf N e; let ρ := rowOf N e; let j := colOf N e
  (k = 0 ∧ isShared N ρ j) ∨ (k = 1 ∧ j + 1 ≤ ρ) ∨ (k = 2 ∧ j ≤ ρ ∧ ρ + 1 < L N) ∨
  (k = 3 ∧ ρ + 1 = L N) ∨ (k = 4 ∧ j = 0)

instance (N e : ℕ) : Decidable (slotValid N e) := by unfold slotValid; infer_instance

def tailN (N e : ℕ) : ℕ :=
  let k := kindOf N e; let ρ := rowOf N e; let j := colOf N e
  if slotValid N e then
    (if k = 0 then node N ρ j 0 else if k = 1 then hOut N ρ j else if k = 2 then vOut N ρ j
     else if k = 3 then vOut N ρ j else sV N (ρ / 2))
  else dummy N e 0

def headN (N e : ℕ) : ℕ :=
  let k := kindOf N e; let ρ := rowOf N e; let j := colOf N e
  if slotValid N e then
    (if k = 0 then node N ρ j 1 else if k = 1 then hIn N ρ (j + 1) else if k = 2 then vIn N (ρ + 1) j
     else if k = 3 then tV N (j / 2) else hIn N ρ 0)
  else dummy N e 1

def alphaQ {N : ℕ} (G : Coordination N) (e : ℕ) : ℚ :=
  let k := kindOf N e; let ρ := rowOf N e; let j := colOf N e
  if slotValid N e then
    (if k = 0 then wgt G ρ j else if k = 1 then (hRow N ρ : ℚ) / (Kc N + 1) else if k = 2 then 0
     else if k = 3 then (dstCost N j : ℚ) else (srcBase N ρ : ℚ) + L N - Wr G ρ)
  else 0

/-- Auxiliary player `a = s * K + k'` serves slot `s = ρ * L + j` (horizontal edge if valid). -/
def auxSrc (N a : ℕ) : ℕ :=
  let s := a / Kc N; let ρ := s / L N; let j := s % L N
  if j + 1 ≤ ρ then hOut N ρ j else node N ρ j 0
def auxDst (N a : ℕ) : ℕ :=
  let s := a / Kc N; let ρ := s / L N; let j := s % L N
  if j + 1 ≤ ρ then hIn N ρ (j + 1) else node N ρ j 0

def srcN (N p : ℕ) : ℕ := if p < N then sV N p else auxSrc N (p - N)
def dstN (N p : ℕ) : ℕ := if p < N then tV N p else auxDst N (p - N)

theorem nE_le_nV (N : ℕ) : 2 * nE N ≤ nV N := by unfold nV; omega

theorem node_lt (N ρ j k : ℕ) (hρ : ρ < L N) (hj : j < L N) (hk : k < 2) :
    node N ρ j k < 2 * (L N * L N) := by
  unfold node
  have : ρ * L N + j < L N * L N := by nlinarith
  omega

theorem L_pos_of (N e : ℕ) (he : e < nE N) : 0 < L N := by
  unfold nE at he
  rcases Nat.eq_zero_or_pos (L N) with h | h
  · rw [h] at he; simp at he
  · exact h

theorem rowOf_lt (N e : ℕ) (hL : 0 < L N) : rowOf N e < L N := by
  unfold rowOf
  apply Nat.div_lt_of_lt_mul
  exact Nat.mod_lt _ (Nat.mul_pos hL hL)

theorem colOf_lt (N e : ℕ) (hL : 0 < L N) : colOf N e < L N := Nat.mod_lt _ hL

theorem vtx_lt_of_node (N v : ℕ) (h : v < 2 * (L N * L N)) : v < nV N := by
  unfold nV; omega

theorem half_lt (N r : ℕ) (h : r < L N) : r / 2 < N := by
  unfold L at h; omega

theorem hIn_lt (N ρ j : ℕ) (hρ : ρ < L N) (hj : j < L N) : hIn N ρ j < nV N :=
  vtx_lt_of_node _ _ (node_lt N ρ j 0 hρ hj (by norm_num))
theorem vIn_lt (N ρ j : ℕ) (hρ : ρ < L N) (hj : j < L N) : vIn N ρ j < nV N := by
  unfold vIn; split_ifs
  · exact vtx_lt_of_node _ _ (node_lt N ρ j 1 hρ hj (by norm_num))
  · exact vtx_lt_of_node _ _ (node_lt N ρ j 0 hρ hj (by norm_num))
theorem hOut_lt (N ρ j : ℕ) (hρ : ρ < L N) (hj : j < L N) : hOut N ρ j < nV N := by
  unfold hOut; split_ifs
  · exact vtx_lt_of_node _ _ (node_lt N ρ j 0 hρ hj (by norm_num))
  · exact vtx_lt_of_node _ _ (node_lt N ρ j 1 hρ hj (by norm_num))
theorem vOut_lt (N ρ j : ℕ) (hρ : ρ < L N) (hj : j < L N) : vOut N ρ j < nV N := by
  unfold vOut; split_ifs
  · exact vtx_lt_of_node _ _ (node_lt N ρ j 0 hρ hj (by norm_num))
  · exact vtx_lt_of_node _ _ (node_lt N ρ j 1 hρ hj (by norm_num))
theorem sV_lt (N i : ℕ) (hi : i < N) : sV N i < nV N := by unfold sV nV; omega
theorem tV_lt (N i : ℕ) (hi : i < N) : tV N i < nV N := by unfold tV nV; omega

theorem tailN_lt (N e : ℕ) (he : e < nE N) : tailN N e < nV N := by
  have hL := L_pos_of N e he
  have hr := rowOf_lt N e hL
  have hc := colOf_lt N e hL
  unfold tailN
  simp only
  split_ifs with hv h0 h1 h2 h3
  · exact vtx_lt_of_node _ _ (node_lt _ _ _ 0 hr hc (by norm_num))
  · exact hOut_lt _ _ _ hr hc
  · exact vOut_lt _ _ _ hr hc
  · exact vOut_lt _ _ _ hr hc
  · exact sV_lt _ _ (half_lt _ _ hr)
  · unfold dummy nV; omega

theorem headN_lt (N e : ℕ) (he : e < nE N) : headN N e < nV N := by
  have hL := L_pos_of N e he
  have hr := rowOf_lt N e hL
  have hc := colOf_lt N e hL
  unfold headN
  simp only
  split_ifs with hv h0 h1 h2 h3
  · exact vtx_lt_of_node _ _ (node_lt _ _ _ 1 hr hc (by norm_num))
  · unfold slotValid at hv; simp only at hv
    exact hIn_lt _ _ _ hr (by omega)
  · unfold slotValid at hv; simp only at hv
    exact vIn_lt _ _ _ (by omega) hc
  · exact tV_lt _ _ (half_lt _ _ hc)
  · exact hIn_lt _ _ _ hr hL
  · unfold dummy nV; omega

theorem aux_slot_lt (N a : ℕ) (ha : a < L N * L N * Kc N) :
    a / Kc N / L N < L N ∧ a / Kc N % L N < L N := by
  have hK : 0 < Kc N := by
    rcases Nat.eq_zero_or_pos (Kc N) with h | h
    · rw [h] at ha; simp at ha
    · exact h
  have hL : 0 < L N := by
    rcases Nat.eq_zero_or_pos (L N) with h | h
    · rw [h] at ha; simp at ha
    · exact h
  have hs : a / Kc N < L N * L N := Nat.div_lt_of_lt_mul (by linarith)
  exact ⟨Nat.div_lt_of_lt_mul hs, Nat.mod_lt _ hL⟩

theorem srcN_lt (N p : ℕ) (hp : p < nP N) : srcN N p < nV N := by
  unfold srcN
  split_ifs with h
  · exact sV_lt _ _ h
  · unfold nP at hp
    obtain ⟨h1, h2⟩ := aux_slot_lt N (p - N) (by omega)
    unfold auxSrc; simp only
    split_ifs
    · exact hOut_lt _ _ _ h1 h2
    · exact vtx_lt_of_node _ _ (node_lt _ _ _ 0 h1 h2 (by norm_num))

theorem dstN_lt (N p : ℕ) (hp : p < nP N) : dstN N p < nV N := by
  unfold dstN
  split_ifs with h
  · exact tV_lt _ _ h
  · unfold nP at hp
    obtain ⟨h1, h2⟩ := aux_slot_lt N (p - N) (by omega)
    unfold auxDst; simp only
    split_ifs with h3
    · exact hIn_lt _ _ _ h1 (by omega)
    · exact vtx_lt_of_node _ _ (node_lt _ _ _ 0 h1 h2 (by norm_num))


/-- The congestion network built from a coordination game. -/
def gridNet {N : ℕ} (G : Coordination N) : Network where
  vertices := nV N
  edges := nE N
  players := nP N
  tail e := ⟨tailN N e.val, tailN_lt N e.val e.isLt⟩
  head e := ⟨headN N e.val, headN_lt N e.val e.isLt⟩
  source p := ⟨srcN N p.val, srcN_lt N p.val p.isLt⟩
  sink p := ⟨dstN N p.val, dstN_lt N p.val p.isLt⟩
  alpha e := alphaQ G e.val

/-- Edge slots of the canonical path of label `r`: source edge, row `r` up to the diagonal
(with the shared edge at every shared position), then column `r` down to the destination edge. -/
def canonSlots (N r : ℕ) : List ℕ :=
  [slot N 4 r 0] ++
  ((List.range r).flatMap fun j =>
    (if isShared N r j then [slot N 0 r j] else []) ++ [slot N 1 r j]) ++
  ((List.range (L N - r)).flatMap fun t =>
    (if isShared N (r + t) r then [slot N 0 (r + t) r] else []) ++
    [if r + t + 1 < L N then slot N 2 (r + t) r else slot N 3 (r + t) r])

/-- The canonical path of label `r` as a list of edges of `gridNet G`. -/
def canonPath {N : ℕ} (G : Coordination N) (r : ℕ) : List (Fin (gridNet G).edges) :=
  (canonSlots N r).filterMap fun e => if h : e < nE N then some ⟨e, h⟩ else none

/-- Its edge set. -/
def canonSet {N : ℕ} (G : Coordination N) (r : ℕ) : Finset (Fin (gridNet G).edges) :=
  (canonPath G r).toFinset

theorem orig_lt {N : ℕ} (i : Fin N) : i.val < nP N := by
  unfold nP; have := i.isLt; omega

/-- The original player `i` of `gridNet G`. -/
def origPlayer {N : ℕ} (G : Coordination N) (i : Fin N) : Fin (gridNet G).players :=
  ⟨i.val, orig_lt i⟩

/-- Decoder: the probability that player `i` uses the canonical path of label `2i+1`
(action `1`), read off a sparse answer. -/
def decodeX {N : ℕ} (G : Coordination N) (a : SparseAnswer (gridNet G)) (i : Fin N) : ℚ :=
  (((a (origPlayer G i)).filter
    (fun en => listEdgeSet (gridNet G) en.1 = canonSet G (2 * i.val + 1))).map Prod.snd).sum

/-- Guaranteed cost of an edge for an original player, whatever the others do: auxiliary
players always load horizontal edges, private source/destination edges cost their coefficient. -/
def baseCost {N : ℕ} (G : Coordination N) (e : ℕ) : ℚ :=
  let k := kindOf N e; let ρ := rowOf N e; let j := colOf N e
  if slotValid N e then
    (if k = 1 then (hRow N ρ : ℚ) else if k = 3 then (dstCost N j : ℚ)
     else if k = 4 then (srcBase N ρ : ℚ) + L N - Wr G ρ else 0)
  else 0

end NetworkEquilibriumCLS.LinearNash.Grid


