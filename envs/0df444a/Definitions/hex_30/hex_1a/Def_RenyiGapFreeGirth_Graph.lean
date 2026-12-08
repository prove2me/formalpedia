-- Prove2me | Definitions.hex_30.hex_1a.Def_RenyiGapFreeGirth_Graph
-- name    : RenyiGapFreeGirth_Graph
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:38.030478+00:00
-- url     : https://prove2.me/theorems/301a8ecf-116b-5376-90dd-959988c936fc
-- title:
--   Coordinate graphs $D(\nu,Q)$, edge colours, paired-colour permutations $P_i$, word evaluation $P_w$, invariants $a_j$
-- statement:
--   For a prime power $Q$ and $\nu\ge2$, $D(\nu,Q)$ has points $(x)$ and lines $[x]$, $x\in\mathbb F_Q^\nu$, with coordinates the first $\nu$ entries of the list $u_1,u_{11},u_{12},u_{21},u_{22},u'_{22},u_{23},u_{32},u_{33},u'_{33},\dots$ (19). A point $p$ and a line $l$ are adjacent when
--
--   $$l_{11}-p_{11}=l_1p_1,\ l_{12}-p_{12}=l_{11}p_1,\ l_{21}-p_{21}=l_1p_{11},$$
--   $$l_{ii}-p_{ii}=l_1p_{i-1,i},\ l'_{ii}-p'_{ii}=l_{i,i-1}p_1,\ l_{i,i+1}-p_{i,i+1}=l_{ii}p_1,\ l_{i+1,i}-p_{i+1,i}=l_1p'_{ii}\ (i\ge2)$$
--
--   for every equation whose left-hand coordinate is among the first $\nu$ (20). The colour of an edge is $p_1+l_1$ (22); $J_c(v)$ is the other end of the colour-$c$ edge at $v$ (23). For even $Q$, an ordering $c_0,\dots,c_{Q-1}$ and the pairs $(\alpha_i,\beta_i)=(c_{2i-2},c_{2i-1})$, $u_i(v)=J_{\alpha_i}(v)$ on points and $J_{\beta_i}(v)$ on lines (24), $P_ie_v=e_{u_i(v)}$ (26), and $P_w=P_{i_1}^{\varepsilon_1}\cdots P_{i_s}^{\varepsilon_s}$ (28). The invariants are $a_j(u)=\sum_{i=0}^j(u_{ii}u'_{j-i,j-i}-u_{i,i+1}u_{j-i,j-i-1})$ (31) with the conventions (30): $u_{00}=-1$, $u'_{00}=1$, $u'_{11}=u_{11}$, $p_{01}=p_1$, $l_{10}=l_1$, $p_{10}=l_{01}=0$, $u_{0,-1}=0$.
--
--   **Formalization Note** The graph is defined for coordinates in an alphabet $C$ mapped into a commutative ring by $e$ ($e=\mathrm{id}$ on $\mathbb F_Q$; for the ordered field $K$ of Section 3.5 the coordinates are the indices $j$ of $c_j$). Vertices are pairs (class, coordinate vector), positions 1-based as in (19). $P_i$ is written entrywise: $(P_i)_{wv}=1$ iff $w$ is the neighbour of $v$ of colour $\alpha_i$ (point) or $\beta_i$ (line). $P_w$ multiplies along the reduced word, inverse letters by the matrix inverse; this is the representation (27) evaluated at $w$.
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Section 3.4, Eqs. (18)-(28), (30)-(31), pp. 7-10

import Mathlib

open Matrix

namespace RenyiGapFreeGirth

/-!
# Coordinate graphs `D(ν, Q)`, edge colours, paired-colour permutations, the invariants `a_j`

arXiv:2610.06533v1, Section 3.4, Eqs. (18)-(28), (30)-(31), (33), pp. 7-10.

A vertex of `D(ν, Q)` is a point `(x)` or a line `[x]`, `x ∈ F_Q^ν` (18). Its coordinates are the
first `ν` entries of the ordered list (19)
`u₁, u₁₁, u₁₂, u₂₁, u₂₂, u'₂₂, u₂₃, u₃₂, u₃₃, u'₃₃, u₃₄, u₄₃, …`,
so position `1` is `u₁`, positions `2, 3, 4` are `u₁₁, u₁₂, u₂₁`, and for `i ≥ 2` positions
`4i−3, 4i−2, 4i−1, 4i` are `u_ii, u'_ii, u_{i,i+1}, u_{i+1,i}`.

The construction is stated for a coordinate alphabet `C` and a map `e : C → R` into a commutative
ring (the field operations): for `D(ν, Q)` itself `C = R = F_Q`, `e = id`; for the fixed ordered
field of Section 3.5 the coordinates are the indices `j ∈ Fin 256` of the elements `c_j`.

* `cv e x pos` : the value of the coordinate at (1-based) position `pos` of the vector `x`.
* `incEq P L pos` : the incidence equation (20) whose left-hand coordinate sits at position `pos`;
  `Incid e p l` imposes those with `pos ≤ ν` ("only equations whose left-hand coordinate occurs among
  the first `ν` coordinates are imposed").
* `coordGraph e ν` : the bipartite graph `D(ν, Q)`.
* `colour e v w = p₁ + l₁` (22).
* `pairPerm e α β` : the permutation matrix `P` of `u(v) = J_α(v)` on points, `J_β(v)` on lines
  (24), (26), written entrywise: `P_{w v} = 1` iff `w` is the neighbour of `v` of colour `α`
  (`v` a point) or `β` (`v` a line).
* `wordEval P w` : `P_w = P_{i₁}^{ε₁} ⋯ P_{i_s}^{ε_s}` for the reduced word of `w` (28).
* `aInv e v j` : the invariant `a_j` (31) with the boundary conventions (30).
-/

noncomputable section

/-- The two vertex classes: points `P` and lines `L`. -/
inductive PL
  | P
  | L
  deriving DecidableEq

instance : Fintype PL where
  elems := {PL.P, PL.L}
  complete := fun x => by cases x <;> simp

/-- Vertices of `D(ν, Q)`: a class tag and `ν` coordinates. -/
abbrev Vtx (ν : ℕ) (C : Type*) := PL × (Fin ν → C)

variable {C R : Type*} [CommRing R] (e : C → R)

/-- The coordinate of `x` at the 1-based position `pos` of the list (19) (`0` outside `1..ν`). -/
def cv {ν : ℕ} (x : Fin ν → C) (pos : ℕ) : R :=
  if h : 0 < pos ∧ pos ≤ ν then e (x ⟨pos - 1, by omega⟩) else 0

/-- Position of `u_ii` (`i ≥ 1`). -/
def posDiag (i : ℕ) : ℕ := if i = 1 then 2 else 4 * i - 3

/-- Position of `u'_ii` (`i ≥ 1`; `u'₁₁ = u₁₁` by (30)). -/
def posDiag' (i : ℕ) : ℕ := if i = 1 then 2 else 4 * i - 2

/-- Position of `u_{i,i+1}` (`i ≥ 0`; `u_{0,1}` is read at the position of `u₁`). -/
def posUp (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 3 else 4 * i - 1

/-- Position of `u_{i+1,i}` (`i ≥ 1`). -/
def posDown (i : ℕ) : ℕ := if i = 1 then 4 else 4 * i

/-- The incidence equation (20) whose left-hand coordinate is at position `pos ≥ 2`, for point
coordinates `P` and line coordinates `L`:
`l₁₁ − p₁₁ = l₁p₁`, `l₁₂ − p₁₂ = l₁₁p₁`, `l₂₁ − p₂₁ = l₁p₁₁`, and for `i ≥ 2`
`l_ii − p_ii = l₁p_{i−1,i}`, `l'_ii − p'_ii = l_{i,i−1}p₁`, `l_{i,i+1} − p_{i,i+1} = l_ii p₁`,
`l_{i+1,i} − p_{i+1,i} = l₁p'_ii`. -/
def incEq (P L : ℕ → R) (pos : ℕ) : Prop :=
  if pos = 2 then L 2 - P 2 = L 1 * P 1
  else if pos = 3 then L 3 - P 3 = L 2 * P 1
  else if pos = 4 then L 4 - P 4 = L 1 * P 2
  else
    let i := (pos + 3) / 4
    if (pos + 3) % 4 = 0 then L pos - P pos = L 1 * P (posUp (i - 1))
    else if (pos + 3) % 4 = 1 then L pos - P pos = L (posDown (i - 1)) * P 1
    else if (pos + 3) % 4 = 2 then L pos - P pos = L (posDiag i) * P 1
    else L pos - P pos = L 1 * P (posDiag' i)

/-- Incidence `p ∼ l` (20): every equation whose left-hand coordinate is among the first `ν`. -/
def Incid {ν : ℕ} (p l : Fin ν → C) : Prop :=
  ∀ pos, 2 ≤ pos → pos ≤ ν → incEq (cv e p) (cv e l) pos

/-- The coordinate graph `D(ν, Q)` of [LUW95, Section 2]: bipartite on points and lines,
`(p) ∼ [l]` iff (20) (`fromRel` symmetrizes the point-to-line relation). -/
def coordGraph (ν : ℕ) : SimpleGraph (Vtx ν C) :=
  SimpleGraph.fromRel fun v w => v.1 = PL.P ∧ w.1 = PL.L ∧ Incid e v.2 w.2

/-- The colour `c = p₁ + l₁` of an edge (22) (symmetric in its endpoints). -/
def colour {ν : ℕ} (v w : Vtx ν C) : R :=
  cv e v.2 1 + cv e w.2 1

open Classical in
/-- The paired-colour permutation matrix for the colour pair `(α, β)` (24), (26):
`P e_v = e_{u(v)}` with `u(v) = J_α(v)` for a point and `J_β(v)` for a line, where `J_c(v)` is the
other endpoint of the colour-`c` edge at `v` (23). -/
def pairPerm (ν : ℕ) (α β : C) : Matrix (Vtx ν C) (Vtx ν C) ℝ :=
  fun w v =>
    if (coordGraph e ν).Adj v w ∧ colour e v w = e (if v.1 = PL.P then α else β) then 1 else 0

/-- Evaluation `P_w = P_{i₁}^{ε₁} ⋯ P_{i_s}^{ε_s}` (28) of the reduced word of `w` at matrices
`P_i` (inverse letters act by the matrix inverse). -/
def wordEval {ι V : Type*} [DecidableEq ι] [Fintype V] [DecidableEq V]
    (P : ι → Matrix V V ℝ) (w : FreeGroup ι) : Matrix V V ℝ :=
  (w.toWord.map fun a => if a.2 then P a.1 else (P a.1)⁻¹).prod

/-- The coordinate invariant `a_j(u) = ∑_{i=0}^{j} (u_ii u'_{j−i,j−i} − u_{i,i+1} u_{j−i,j−i−1})`
(31), with the conventions (30): `u₀₀ = −1`, `u'₀₀ = 1`, `u'₁₁ = u₁₁`, `p₀₁ = p₁`, `l₁₀ = l₁`,
`p₁₀ = l₀₁ = 0`, `u_{0,−1} = 0`. Here `dn k = u_{k,k−1}`. -/
def aInv {ν : ℕ} (v : Vtx ν C) (j : ℕ) : R :=
  let c : ℕ → R := cv e v.2
  let dg : ℕ → R := fun i => if i = 0 then -1 else c (posDiag i)
  let dg' : ℕ → R := fun i => if i = 0 then 1 else c (posDiag' i)
  let up : ℕ → R := fun i => if i = 0 then (if v.1 = PL.P then c 1 else 0) else c (posUp i)
  let dn : ℕ → R := fun k =>
    if k = 0 then 0 else if k = 1 then (if v.1 = PL.P then 0 else c 1) else c (posDown (k - 1))
  ∑ i ∈ Finset.range (j + 1), (dg i * dg' (j - i) - up i * dn (j - i))

end

end RenyiGapFreeGirth


