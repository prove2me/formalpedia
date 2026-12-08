-- Prove2me | Definitions.hex_e2.hex_30.Def_ModularHypQEC_SeedLoop
-- name    : ModularHypQEC_SeedLoop
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:40.901781+00:00
-- url     : https://prove2.me/theorems/e230d993-0b14-5569-96de-1deba3a77139
-- title:
--   Seed loops of the 8.8.8 semi-hyperbolic colour code, their boundary stabilizers, sides and loop logicals $X^\sigma_C,Z^\sigma_C$
-- statement:
--   A seed loop is a homologically non-trivial closed path of $t$ base edges $e_0,\dots,e_{t-1}$ of $T^\triangle$. In $T^\triangle_L$ it passes through $tL$ fine vertices, $t$ of them corners; these plaquettes straddle the loop and are its boundary stabilizers $u_j$, $j=(i,a)$ with $0\le a<L$ (the point at distance $a$ from the start of $e_i$; $a=0$ is a corner), in cyclic order.
--
--   The loop is recorded by: the common base colour $k$ of its edges; for each $i$ the base triangle $h_i$ containing $e_i$ on side 0 (so $e_i=h_i\langle r_k\rangle$, and $h_ir_k$ lies on side 1); the index $s_i$ of the corner of $h_i$ where $e_i$ starts; and $\mathrm{turn}_i\in\{0,1,2\}$. It is admissible when $t>0$, $s_i\neq k$, $s_{i+1}$ is the corner where $e_i$ ends, $h_{i+1}=h_i\,r_{s_i}r_kr_{s_i}\cdots$ ($2\,\mathrm{turn}_i+1$ factors: walking around the corner $w_{i+1}$ on side 0 from $h_i$ to $h_{i+1}$ through $2\,\mathrm{turn}_i+2$ triangles), the $tL$ boundary plaquettes are pairwise distinct, no corner plaquette on the loop has the colour $c_B$ called blue, and $\sum_ie_i$ is not a boundary in $T^\triangle$. So the weight-6 boundary stabilizers split 3-3 and the weight-8 corner stabilizers split 2-6, 4-4 or 6-2 across the loop (SI p. 44).
--
--   The side-0 qubits of a boundary plaquette $u_j$ are those in $h_i$ (interior point of $e_i$) or, for a corner, those in the side-0 triangles around it; the side-1 qubits are the others.
--
--   **Loop logicals (S34).** On side $\sigma$ the qubits of the boundary plaquettes form the path $\alpha^\sigma$ of $T_L$ along the loop. Two qubits $\tau\neq\tau'$ on side $\sigma$ of $u_j$ that share a second fine vertex $x$ are joined by the edge of $T_L$ crossing $u_j$–$x$, whose colour differs from those of $u_j$ and $x$. $V(\alpha^\sigma_C)$ is the set of qubits at the endpoints of the colour-$C$ edges of $\alpha^\sigma$, and $X^\sigma_C$, $Z^\sigma_C$, $Y^\sigma_C$ are $X$, $Z$, $Y$ on $V(\alpha^\sigma_C)$.
--
--   **Formalization Note** "Along module boundaries" adds no condition here. Quadrilateral modules pair base triangles across edges of one chosen colour (SI p. 36), and all loop edges have the same colour $k$, so the loop runs along the module boundaries of either partition whose pairing colour is not $k$. With 2-6, 4-4 or 6-2 corner splits, consecutive loop edges always have the same colour.
-- source:
--   Higgott, Sayginel, Heras, He, Jochym-O'Connor, Senior, Zhang, Edlich, Spencer, McEwen, Gidney, Bausch, Kohli, Neven, Low-Overhead Quantum Error Correction with Boundary-Connected Planar Modules, arXiv:2610.03682v1, Section S6 A, SI pp. 43-45 (PDF 62-64); Section S5 A, (S33)-(S34), SI pp. 35-36 (PDF 54-55)

import Mathlib
import Definitions.hex_24.hex_19.Def_ModularHypQEC_SemiHyperbolic

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Classical

namespace ModularHypQEC

/-!
# Seed loops, boundary stabilizers, the two sides of the loop and the loop logicals

Higgott et al., arXiv:2610.03682v1, Section S6 A (SI pp. 43-45 = PDF 62-64), Claim 1 and its
proof (SI p. 47 = PDF 66), Section S5 A (S33)-(S34) (SI pp. 35-36 = PDF 54-55).

**Seed loop.** A seed loop is a homologically non-trivial closed path of `t` base edges
`e₀, …, e_{t−1}` of `T△` along which the colour-code logicals are supported. In `T△_L` it runs
through the `tL` fine vertices on these edges (the plaquettes it traverses, `t` of them corner
plaquettes); these plaquettes straddle the loop and are its *boundary stabilizers*. The loop is
recorded by
* `k`: the base colour of its edges (every loop edge is opposite a corner of index `k`);
* `h i`: the base triangle containing `e_i` on side `0` of the loop (so `e_i = h i·⟨r k⟩` and
  `h i * r k` is the triangle across `e_i`, on side `1`);
* `s i`: the index of the corner of `h i` where `e_i` starts (`e_i` ends at corner
  `third (s i) k`);
* `turn i`: at the corner `w_{i+1}` between `e_i` and `e_{i+1}` the weight-8 corner plaquette
  has `2·turn i + 2 ∈ {2, 4, 6}` of its qubits on side `0`: it splits `2-6`, `4-4` or `6-2`
  (SI p. 44: "the stabilizer can either have a 4-4 or 2-6 split"). Walking around `w_{i+1}` on
  side `0` from `h i` one crosses alternately the edges opposite corners `s i` and `k`, and
  reaches `h (i+1) = h i · r_{s i} r_k r_{s i} ⋯` (`2·turn i + 1` factors).

The boundary stabilizer `u j`, `j = (i, a)`, `0 ≤ a < L`, is the fine vertex at distance `a`
from the start of `e_i` (`a = 0`: the corner `w_i`). Its qubits split into the two sides of the
loop. A seed loop is admissible (Setting S) when it is simple, homologically non-trivial, and no
corner plaquette has the colour `cB` called *blue* ("we will choose the seed loops such that the
corner plaquettes are always green or red", SI p. 45).

**Loop logicals (S34).** On side `σ` the qubits of the boundary stabilizers form the path `α^σ`
of the colour code tiling `T_L` along the loop: consecutive qubits around a boundary plaquette
`u j` on side `σ` are joined by the `T_L`-edge crossing the fine edge `u j – x`, whose colour is
the third colour, different from those of `u j` and `x`. `X^σ_C` (`Z^σ_C`) is `X` (`Z`) on
`V(α^σ_C)`, the qubits at the endpoints of the colour-`C` edges of `α^σ`.
-/

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- The colour different from `a` and `b` (for `a ≠ b`). -/
def third (a b : Fin 3) : Fin 3 := -(a + b)

/-- The data of a seed loop of `t` base edges (see the module docstring). -/
structure SeedLoop (G : Type) where
  /-- number of base edges (base triangles whose boundaries the loop traverses) -/
  t : ℕ
  /-- base colour of the loop edges -/
  k : Fin 3
  /-- side-0 base triangle of each loop edge -/
  h : Fin t → G
  /-- start corner of each loop edge in its side-0 triangle -/
  s : Fin t → Fin 3
  /-- the side-0 part of the corner plaquette after edge `i` has `2·turn i + 2` qubits -/
  turn : Fin t → Fin 3

namespace SeedLoop

variable (γ : SeedLoop G)

/-- Cyclic successor of a loop edge. -/
def cnext (i : Fin γ.t) : Fin γ.t := ⟨(i.1 + 1) % γ.t, Nat.mod_lt _ (by have := i.2; omega)⟩

/-- Cyclic predecessor of a loop edge. -/
def cprev (i : Fin γ.t) : Fin γ.t := ⟨(i.1 + γ.t - 1) % γ.t, Nat.mod_lt _ (by have := i.2; omega)⟩

/-- Indices `(i, a)` of the boundary stabilizers, `0 ≤ a < L`, in cyclic order along the loop. -/
abbrev PIdx (L : ℕ) := Fin γ.t × Fin L

/-- The next boundary stabilizer along the loop. -/
def pnext {L : ℕ} (j : γ.PIdx L) : γ.PIdx L :=
  if h : j.2.1 + 1 < L then (j.1, ⟨j.2.1 + 1, h⟩) else (γ.cnext j.1, ⟨0, by have := j.2.2; omega⟩)

/-- The previous boundary stabilizer along the loop. -/
def pprev {L : ℕ} (j : γ.PIdx L) : γ.PIdx L :=
  if j.2.1 = 0 then (γ.cprev j.1, ⟨L - 1, by have := j.2.2; omega⟩)
  else (j.1, ⟨j.2.1 - 1, by have := j.2.2; omega⟩)

end SeedLoop

/-- The alternating word `r a · r b · r a ⋯` with `n` factors. -/
def altWord (r : Fin 3 → G) (a b : Fin 3) : ℕ → G
  | 0 => 1
  | n + 1 => altWord r a b n * (if n % 2 = 0 then r a else r b)

/-- The point at distance `a` from corner `s` on the edge opposite corner `k` of a patch
(coordinates `p_s = L − a`, `p_k = 0`, `p_{third s k} = a`). -/
def edgePt (L : ℕ) (s k : Fin 3) (a : ℕ) : Pt L :=
  if h : s ≠ k ∧ a ≤ L then
    mkPt L (fun m => if m = k then 0 else if m = s then L - a else a)
      (by
        obtain ⟨h1, h2⟩ := h
        fin_cases s <;> fin_cases k <;> simp_all)
  else cornerPt L 0

variable (r : Fin 3 → G) (L : ℕ)

namespace SeedLoop

variable (γ : SeedLoop G)

/-- The boundary stabilizer (fine vertex) `u j` of the loop. -/
def u (j : γ.PIdx L) : FineVertex r L :=
  fineVertex r L (γ.h j.1) (edgePt L (γ.s j.1) γ.k j.2.1)

/-- The base 1-chain of the loop: the sum of its base edges. -/
def baseChain : (baseComplex r).E → ZMod 2 :=
  fun e => ∑ i : Fin γ.t, if e = baseEdge r γ.k (γ.h i) then 1 else 0

/-- The side-0 base triangles around the corner `w_{i+1}` that ends edge `i`. -/
def arc (i : Fin γ.t) : Finset G :=
  Finset.univ.filter fun g =>
    ∃ n ≤ 2 * (γ.turn i).1 + 1, g = γ.h i * altWord r (γ.s i) γ.k n

/-- The qubits of the boundary stabilizer `u j` on side `0` of the loop: for an interior point
of `e_i` those in the base triangle `h i`; for the corner `w_i` those in the side-0 arc of base
triangles around it. -/
def side0 (j : γ.PIdx L) : Finset (Qb G L) :=
  if j.2.1 = 0 then (vsupp r L (γ.u r L j)).filter fun q => q.1 ∈ γ.arc r (γ.cprev j.1)
  else (vsupp r L (γ.u r L j)).filter fun q => q.1 = γ.h j.1

/-- The qubits of the boundary stabilizer `u j` on side `σ` of the loop. -/
def side (j : γ.PIdx L) (σ : Fin 2) : Finset (Qb G L) :=
  if σ = 0 then γ.side0 r L j else vsupp r L (γ.u r L j) \ γ.side0 r L j

/-- An admissible seed loop (Setting S, Section S6 A): consecutive edges meet at corners with
consistent sides and a `2-6`, `4-4` or `6-2` corner split, the traversed plaquettes are pairwise
distinct (the loop is simple), no corner plaquette is blue (colour `cB`), and the loop is
homologically non-trivial. -/
def IsAdmissible (cB : Fin 3) : Prop :=
  0 < γ.t ∧
  (∀ i, γ.s i ≠ γ.k) ∧
  (∀ i, γ.s (γ.cnext i) = third (γ.s i) γ.k) ∧
  (∀ i, γ.h (γ.cnext i) = γ.h i * altWord r (γ.s i) γ.k (2 * (γ.turn i).1 + 1)) ∧
  Function.Injective (γ.u r L) ∧
  (∀ j : γ.PIdx L, j.2.1 = 0 → fineCol r L (γ.u r L j) ≠ cB) ∧
  ¬ (baseComplex r).IsBoundary (γ.baseChain r)

/-- `V(α^σ_C)`: the qubits at the endpoints of the colour-`C` edges of the path `α^σ` of `T_L`
along side `σ` of the loop. Two qubits `τ ≠ τ'` on side `σ` of the same boundary plaquette `u j`
that share a second fine vertex `x` are joined in `α^σ` by the `T_L`-edge crossing `u j – x`,
whose colour is the one different from the colours of `u j` and `x`. -/
def logicalSupport (C : Fin 3) (σ : Fin 2) : Finset (Qb G L) :=
  Finset.univ.filter fun τ =>
    ∃ j : γ.PIdx L, fineCol r L (γ.u r L j) ≠ C ∧ τ ∈ γ.side r L j σ ∧
      ∃ τ' ∈ γ.side r L j σ, τ' ≠ τ ∧
        ∃ c c' : Fin 3, qVert r L τ c = qVert r L τ' c' ∧ qVert r L τ c ≠ γ.u r L j ∧
          fineCol r L (qVert r L τ c) ≠ C

end SeedLoop

end ModularHypQEC


