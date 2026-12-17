-- Prove2me | Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
-- name    : CarbonPricingTraffic_PiecewiseAffine
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:12.899483+00:00
-- url     : https://prove2.me/theorems/75078d2f-3749-5677-afe1-de06acac5081
-- title:
--   Networks with separable piecewise affine costs, edge states and equilibrium curves (Section 5)
-- statement:
--   A **network** has nodes $V$, edges $E$ (with tail and head), commodities with source $s_i$, sink $t_i$ and demand $d_i$, and edge costs of the form (10): breakpoints $0=\sigma_{e,0}<\sigma_{e,1}<\dots<\sigma_{e,K}<\sigma_{e,K+1}=\infty$ and $c^\lambda_e(z)=a_{e,k}z+b_{e,k}+g_e\lambda$ for $z\in[\sigma_{e,k},\sigma_{e,k+1})$, $k=0,\dots,K$.
--
--   1. **Well-formed** (Section 2 and (10)): $d_i>0$; some simple $s_i$–$t_i$ path exists; breakpoints positive and increasing; $a_{e,k}>0$; $g_e\ge0$; $c^0_e$ continuous, strictly increasing and nonnegative on $[0,\infty)$.
--   2. $P_i$ is the set of **simple $s_i$–$t_i$ paths**; travel times $\tau_{i,p}(x)=\sum_{e\in p}c^0_e(x_e)$ with edge loads $x_e=\sum_{(i,p):e\in p}x_{i,p}$; constant externality $g_{i,p}=\sum_{e\in p}g_e$; $\mathrm{WE}(\lambda)$ and $G$ as in the model.
--   3. The **commodity–edge flow** of a path flow: $x_{i,e}=\sum_{p\in P_i,e\in p}x_{i,p}$.
--   4. $\phi_{i,v}(\lambda)$: shortest simple $s_i$–$v$ path length under the lengths $c^\lambda_e(x_e)$; the **active support** $S(\lambda)=\{(i,e{=}vw): v \text{ reachable from } s_i,\ c^\lambda_e(x_e)=\phi_{i,w}-\phi_{i,v}\}$; the **active parts** $\ell_e(\lambda)$ with $x_e\in[\sigma_{e,\ell},\sigma_{e,\ell+1})$; the **edge state** $(S(\lambda),\ell(\lambda))$.
--   5. A curve $f$ is **continuous and piecewise affine with $n$ breakpoints** on $[0,\infty)$ if it is continuous there and affine on $[t_k,t_{k+1}]$ for knots $0=t_0<\dots<t_n$ and on $[t_n,\infty)$. A curve **interpolates** knots $t_k$ and values $X_k$ if it takes $X_k$ at $t_k$, is affine between knots and constant $X_n$ from $t_n$ on.
--
--   **Formalization Note** $V,E,I$ are `Fin nV`, `Fin nE`, `Fin nI`; simple paths are duplicate-free edge lists forming a walk with no repeated node. The data are real here; rationality enters in the computation model. $\phi_{i,v}$ is only used when $v$ is reachable.
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 2 and Section 5, (10), (12), (13), pp. 9, 26–29

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-!
# Section 5: networks with separable, piecewise affine edge costs

Griesbach, Harks, Klimm, Markl and Warode, *Carbon Pricing in Traffic Networks*,
arXiv:2508.09280v2, Section 2 (graph, simple paths, p. 9), Section 5 (the cost functions (10),
p. 26; commodity–edge flows, p. 26; shortest-path potentials, active support and active function
parts, the edge state (12)–(13), pp. 27, 29), and the continuous piecewise affine curves of
Theorem 5.1 (p. 27).

**Formalization Note.**
* A network has nodes `Fin nV`, edges `Fin nE` with `tail`/`head`, commodities `Fin nI` with source,
  sink and demand, and `K + 1` cost parts per edge (p. 26: every edge has `K+1` parts). Indexing by
  `Fin` is an encoding of the finite sets `V`, `E`, `I`.
* `bp e k` is the breakpoint `σ_{e,k+1}` (`k = 0, …, K−1`); `σ_{e,0} = 0` and `σ_{e,K+1} = ∞` are
  implicit. `slope e k = a_{e,k}`, `offset e k = b_{e,k}` (`k = 0, …, K`), `ext e = g_e`.
* `piece e z` is the index `k` with `σ_{e,k} ≤ z < σ_{e,k+1}` (the number of breakpoints `≤ z`; for
  strictly increasing positive breakpoints and `z ≥ 0` this is that index), and
  `travelCost e z = a_{e,k} z + b_{e,k}` is `c^0_e(z)`; `edgeCost e t z = c^t_e(z) = travelCost e z + g_e t`
  as in (10).
* `WellFormed` collects the standing assumptions of Section 2 and of (10): demands `> 0`, `t_i`
  reachable from `s_i` (a simple `s_i`–`t_i` path exists), `0 < σ_{e,1} < … < σ_{e,K}`,
  `a_{e,k} > 0`, `g_e ≥ 0`, and `c^0_e` continuous, strictly increasing and nonnegative on
  `[0, ∞)`. The paper's rationality of `a, b, g` is imposed only where the computational clauses
  need it (`Def_CarbonPricingTraffic_Computation`).
* `P_i` is the set of simple `s_i`–`t_i` paths, encoded as duplicate-free edge lists that form a
  walk from `s_i` to `t_i` visiting no node twice. The path-flow instance is `toInst`; travel time
  `τ_{i,p}(x) = ∑_{e ∈ p} c^0_e(x_e)` and constant externality `g_{i,p} = ∑_{e ∈ p} g_e` (separable),
  so `WE(λ)` is the abstract `WE1` of the model.
* `ceFlow x (i, e) = ∑_{p ∈ P_i, e ∈ p} x_{i,p}` is the commodity–edge flow of a path flow; the
  curve of Theorem 5.1 takes values in `ℝ^{I×E}` and `x(λ) ∈ WE(λ)` means `x(λ) = ceFlow x` for
  some path flow `x ∈ WE(λ)`.
* `dist x t i v` is `ϕ_{i,v}(λ)`: the length of a shortest simple `s_i`–`v` path under the edge
  lengths `c^λ_e(x_e)` (nonnegative, so simple paths suffice); it is a real `iInf` over a finite
  type, the minimum when `v` is reachable, and an irrelevant value otherwise (p. 27: "the exact
  value does not matter"), since only edges whose tail is reachable from `s_i` are examined.
* The edge state of `(x, λ)` is `(S(λ), ℓ(λ))` of (12)–(13), computed from an equilibrium `x`; the
  paper notes edge loads, hence edge states, do not depend on the choice of `x ∈ WE(λ)`.
* `IsContPiecewiseAffine f n`: `f` is continuous on `[0, ∞)` and there are `0 = t_0 < t_1 < … < t_n`
  with `f` affine on every `[t_k, t_{k+1}]` and on `[t_n, ∞)`; `t_1, …, t_n` are the `n` breakpoints.
* `IsInterpolant f t X`: `f(t_k) = X_k`, `f` affine on every `[t_k, t_{k+1}]` and constant `X_n` on
  `[t_n, ∞)` (the shape of the computed curve in the proof of Theorem 5.1).
-/

open scoped BigOperators

/-- A network with separable, piecewise affine edge costs of the form (10) and one externality
class (p. 26). -/
structure PANetwork where
  nV : ℕ
  nE : ℕ
  nI : ℕ
  K : ℕ
  tail : Fin nE → Fin nV
  head : Fin nE → Fin nV
  src : Fin nI → Fin nV
  snk : Fin nI → Fin nV
  dem : Fin nI → ℝ
  /-- `bp e k = σ_{e,k+1}`. -/
  bp : Fin nE → Fin K → ℝ
  /-- `slope e k = a_{e,k}`. -/
  slope : Fin nE → Fin (K + 1) → ℝ
  /-- `offset e k = b_{e,k}`. -/
  offset : Fin nE → Fin (K + 1) → ℝ
  /-- `ext e = g_e`. -/
  ext : Fin nE → ℝ

namespace PANetwork

variable (N : PANetwork)

/-- `l` is a walk from `v` to `w` (consecutive edges head to tail). -/
def IsWalk : Fin N.nV → List (Fin N.nE) → Fin N.nV → Prop
  | v, [], w => v = w
  | v, e :: l, w => N.tail e = v ∧ IsWalk (N.head e) l w

/-- The node sequence of a walk starting at `v`. -/
def walkNodes : Fin N.nV → List (Fin N.nE) → List (Fin N.nV)
  | v, [] => [v]
  | v, e :: l => v :: walkNodes (N.head e) l

/-- Simple `v`–`w` paths: duplicate-free edge lists forming a walk from `v` to `w` that visits no
node twice. -/
def SPathBetween (v w : Fin N.nV) : Type :=
  {l : List (Fin N.nE) // l.Nodup ∧ N.IsWalk v l w ∧ (N.walkNodes v l).Nodup}

noncomputable instance (v w : Fin N.nV) : Fintype (N.SPathBetween v w) :=
  have : Finite (N.SPathBetween v w) :=
    Finite.of_injective (fun p : N.SPathBetween v w => (⟨p.1, p.2.1⟩ : {l : List (Fin N.nE) // l.Nodup}))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  Fintype.ofFinite _

/-- `P_i`: the simple `s_i`–`t_i` paths of commodity `i`. -/
abbrev SPath (i : Fin N.nI) : Type := N.SPathBetween (N.src i) (N.snk i)

/-- The active cost part `k` of edge `e` at load `z` (`σ_{e,k} ≤ z < σ_{e,k+1}`). -/
noncomputable def piece (e : Fin N.nE) (z : ℝ) : Fin (N.K + 1) :=
  open Classical in
  ⟨(Finset.univ.filter (fun k : Fin N.K => N.bp e k ≤ z)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

/-- `c^0_e(z) = a_{e,k} z + b_{e,k}` on the part `k` containing `z` (10). -/
noncomputable def travelCost (e : Fin N.nE) (z : ℝ) : ℝ :=
  N.slope e (N.piece e z) * z + N.offset e (N.piece e z)

/-- `c^t_e(z) = a_{e,k} z + b_{e,k} + g_e t` (10). -/
noncomputable def edgeCost (e : Fin N.nE) (t z : ℝ) : ℝ := N.travelCost e z + N.ext e * t

/-- The standing assumptions of Sections 2 and 5 on a network. -/
def WellFormed : Prop :=
  (∀ i, 0 < N.dem i) ∧ (∀ i, Nonempty (N.SPath i)) ∧
  (∀ e (k : Fin N.K), 0 < N.bp e k) ∧ (∀ e, StrictMono (N.bp e)) ∧
  (∀ e k, 0 < N.slope e k) ∧ (∀ e, 0 ≤ N.ext e) ∧
  (∀ e, ContinuousOn (N.travelCost e) (Set.Ici 0)) ∧
  (∀ e, StrictMonoOn (N.travelCost e) (Set.Ici 0)) ∧
  (∀ e, ∀ z, 0 ≤ z → 0 ≤ N.travelCost e z)

/-- The path-flow instance (commodities `Fin nI`, paths `P_i`, demands) of a well-formed network. -/
noncomputable def toInst (hN : N.WellFormed) : Inst where
  I := Fin N.nI
  P := N.SPath
  instNonemptyP := hN.2.1
  d := N.dem
  d_pos := hN.1

/-- Path flows of the network. -/
abbrev PFlow : Type := (Σ i : Fin N.nI, N.SPath i) → ℝ

/-- The edge load `x_e = ∑_{(i,p) : e ∈ p} x_{i,p}`. -/
noncomputable def load (x : N.PFlow) (e : Fin N.nE) : ℝ :=
  ∑ ip : (Σ i : Fin N.nI, N.SPath i), if e ∈ ip.2.1 then x ip else 0

/-- The commodity–edge flow `x_{i,e} = ∑_{p ∈ P_i, e ∈ p} x_{i,p}`. -/
noncomputable def ceFlow (x : N.PFlow) : Fin N.nI × Fin N.nE → ℝ :=
  fun ie => ∑ p : N.SPath ie.1, if ie.2 ∈ p.1 then x ⟨ie.1, p⟩ else 0

/-- Separable travel time `τ_{i,p}(x) = ∑_{e ∈ p} c^0_e(x_e)`. -/
noncomputable def tau (x : N.PFlow) : N.PFlow :=
  fun ip => (ip.2.1.map (fun e => N.travelCost e (N.load x e))).sum

/-- Separable constant externality `g_{i,p} = ∑_{e ∈ p} g_e`. -/
def pathExt (ip : Σ i : Fin N.nI, N.SPath i) : ℝ := (ip.2.1.map N.ext).sum

/-- `WE(λ)` of the network: Wardrop equilibria of `c^λ` (path flows). -/
noncomputable def WEq (hN : N.WellFormed) (t : ℝ) : Set N.PFlow :=
  (N.toInst hN).WE1 N.tau N.pathExt t

/-- The total externality `G(x) = ∑_e g_e x_e = ∑_{(i,p)} g_{i,p} x_{i,p}`. -/
noncomputable def Gx (x : N.PFlow) : ℝ := ∑ ip, N.pathExt ip * x ip

/-- `ϕ_{i,v}(λ)`: the shortest simple `s_i`–`v` path length for edge lengths `c^λ_e(x_e)`. -/
noncomputable def dist (x : N.PFlow) (t : ℝ) (i : Fin N.nI) (v : Fin N.nV) : ℝ :=
  ⨅ p : N.SPathBetween (N.src i) v, (p.1.map (fun e => N.edgeCost e t (N.load x e))).sum

/-- The active support `S(λ)` (12): pairs `(i, e = vw)` with `v` reachable from `s_i` and
`c^λ_e(x_e) = ϕ_{i,w} − ϕ_{i,v}`. -/
noncomputable def activeSupport (x : N.PFlow) (t : ℝ) : Finset (Fin N.nI × Fin N.nE) :=
  open Classical in
  Finset.univ.filter (fun ie =>
    Nonempty (N.SPathBetween (N.src ie.1) (N.tail ie.2)) ∧
      N.edgeCost ie.2 t (N.load x ie.2) = N.dist x t ie.1 (N.head ie.2) - N.dist x t ie.1 (N.tail ie.2))

/-- The active function parts `ℓ(λ)` (13). -/
noncomputable def activeParts (x : N.PFlow) : Fin N.nE → Fin (N.K + 1) :=
  fun e => N.piece e (N.load x e)

/-- The edge state `(S(λ), ℓ(λ))` of an equilibrium `x` at price `t`. -/
noncomputable def edgeState (x : N.PFlow) (t : ℝ) :
    Finset (Fin N.nI × Fin N.nE) × (Fin N.nE → Fin (N.K + 1)) :=
  (N.activeSupport x t, N.activeParts x)

end PANetwork

section Curves

variable {ι : Type}

/-- `f` is affine on `S`: `f(t) = a + t b` for `t ∈ S`. -/
def AffineOnSet (f : ℝ → ι → ℝ) (S : Set ℝ) : Prop :=
  ∃ a b : ι → ℝ, ∀ t ∈ S, f t = a + t • b

/-- `f` is continuous and piecewise affine on `[0, ∞)` with the `n` breakpoints `t_1 < … < t_n`. -/
def IsContPiecewiseAffine [TopologicalSpace (ι → ℝ)] (f : ℝ → ι → ℝ) (n : ℕ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
    (∀ k : Fin n, AffineOnSet f (Set.Icc (t k.castSucc) (t k.succ))) ∧
    AffineOnSet f (Set.Ici (t (Fin.last n)))

/-- `f` interpolates the knots `t_0 < … < t_n` with values `X_k`: affine between consecutive knots
and constant `X_n` from `t_n` on. -/
def IsInterpolant {n : ℕ} (f : ℝ → ι → ℝ) (t : Fin (n + 1) → ℝ) (X : Fin (n + 1) → ι → ℝ) :
    Prop :=
  (∀ k, f (t k) = X k) ∧ (∀ k : Fin n, AffineOnSet f (Set.Icc (t k.castSucc) (t k.succ))) ∧
    ∀ s, t (Fin.last n) ≤ s → f s = X (Fin.last n)

end Curves

end CarbonPricingTraffic


