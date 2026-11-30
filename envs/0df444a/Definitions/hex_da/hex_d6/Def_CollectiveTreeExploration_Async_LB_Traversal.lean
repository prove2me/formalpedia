-- Prove2me | Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal
-- name    : CollectiveTreeExploration_Async_LB_Traversal
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T20:17:07.463827+00:00
-- url     : https://prove2.me/theorems/dad6b197-eccc-563f-89ae-d54bcdee47b9
-- title:
--   Fractional layered tree traversal: instances, configurations, transport cost
-- statement:
--   **Fractional layered tree traversal** (Cosson–Massoulié 2025, §2.1–§2.2 and §5.1).
--
--   *Nodes and layers.* Nodes are finite lists of port numbers $u=(u_1,\dots,u_d)$; the root is the empty list $r$, the depth of $u$ is $d(u)=d$, and the children of $u$ are $(u,0),(u,1),\dots$. An instance of tree traversal is a sequence of elementary updates $h=(\ell_1,c_1),\dots,(\ell_T,c_T)$ revealed online, starting from the layer $L(0)=\{r\}$:
--   $$L(t)=\bigl(L(t-1)\setminus\{\ell_t\}\bigr)\cup\{(\ell_t,0),\dots,(\ell_t,c_t-1)\}.$$
--   The update is a *leaf deletion* if $c_t=0$ and a *leaf fork* otherwise. The instance is *well formed* if each $\ell_t\in L(t-1)$ and every layer is nonempty; it has *width* $\le w$ if $|L(t)|\le w$ for all $t$. The underlying tree is the set of all ancestors of nodes of the layers; $\mathcal L$ denotes its number of nodes and $D$ its depth (the largest depth of a node of some layer).
--
--   *Configurations and transport.* A configuration on a layer $L$ is a probability distribution $x$ on $L$; its node mass at $u$ is $x_u=\sum_{\ell\in L,\ u\preceq \ell} x_\ell$ (mass of the subtree below $u$). The transport cost between two configurations is
--   $$\mathrm{OT}(x,x')=\sum_{u}|x_u-x'_u|,$$
--   the optimal transport (earth mover) distance in the tree metric.
--
--   *Algorithms.* A deterministic fractional traversal algorithm maps every revealed prefix $L(\le t)$ (equivalently, the updates seen so far) to a configuration $x(t)$ on $L(t)$; its cost on an instance is $\mathrm{Cost}=\sum_{t<T}\mathrm{OT}(x(t),x(t+1))$. It has *$(a,b)$ overhead* if $\mathrm{Cost}\le a\mathcal L+bD$ on every well-formed instance (Definition 5.1), and is *$C$-competitive for width $w$* if $\mathrm{Cost}\le C D$ on every well-formed instance of width $\le w$.
--
--   These notions are used to transfer the $\Omega(w^2)$ lower bound for fractional (equivalently, randomized) layered tree traversal to asynchronous collective tree exploration.
--
--   **Formalization Note** `layer h` folds the updates; `FracAlg := List Update → List ℕ → ℝ` (online by construction); `Feasible x` / `FeasibleW w x` require a configuration on every well-formed instance (of width $\le w$); `transport S μ ν` sums $|μ_u-ν_u|$ over the ancestors of the finite support `S` (the union of the two consecutive layers); `cost`, `numNodes`, `depth`, `HasOverhead`, `Competitive` are as above.
-- source:
--   Cosson–Massoulié, Asynchronous Collective Tree Exploration: Communication Meets Randomness (2025), §2.1 Notation (layers, configurations X(L), OT), §2.2 problem input and fractional algorithms (pp. 3–5), §5.1 Definition 5.1 (overhead, p. 9); elementary updates as in §5.2 Preliminaries (p. 10).

import Mathlib

namespace CollectiveTreeExploration.Async.LB

open scoped BigOperators

noncomputable section

open Classical

/-! # Fractional layered tree traversal (Cosson–Massoulié 2025, §2.1–2.2 and §5)

Nodes are port-number addresses `List ℕ` (the root is `[]`, the children of `u` are
`u ++ [0], u ++ [1], …`). An instance is revealed by elementary updates starting from the layer
`{[]}`: an update `(ℓ, c)` replaces the active leaf `ℓ` by its `c` children
`ℓ ++ [0], …, ℓ ++ [c - 1]` (`c = 0` is a leaf deletion, `c ≥ 1` a leaf fork). A fractional
algorithm maps the revealed history to a probability distribution on the current layer; it pays
the optimal transport distance `OT(x, x') = ∑_u |x_u - x'_u|` between consecutive configurations,
where `x_u` is the mass of the subtree below `u`. -/

/-- An elementary update `(ℓ, c)`: the active leaf `ℓ` is replaced by its `c` children. -/
abbrev Update := List ℕ × ℕ

/-- The effect of one elementary update on a layer. -/
def applyUpdate (L : Finset (List ℕ)) (u : Update) : Finset (List ℕ) :=
  L.erase u.1 ∪ (Finset.range u.2).image (fun i => u.1 ++ [i])

/-- The layer `L(h)` after the updates `h`, starting from the root layer `{[]}`. -/
def layer (h : List Update) : Finset (List ℕ) := h.foldl applyUpdate {[]}

/-- A well-formed instance: every update acts on a leaf of the current layer and leaves a
nonempty layer. -/
def WellFormed (h : List Update) : Prop :=
  ∀ (p : List Update) (u : Update), p ++ [u] <+: h → u.1 ∈ layer p ∧ (layer (p ++ [u])).Nonempty

/-- Width at most `w`: every layer of the instance has at most `w` nodes. -/
def HasWidth (w : ℕ) (h : List Update) : Prop :=
  ∀ p : List Update, p <+: h → (layer p).card ≤ w

/-- A configuration on the layer `L`: a probability distribution on `L`. -/
def IsConfig (L : Finset (List ℕ)) (μ : List ℕ → ℝ) : Prop :=
  (∀ v, 0 ≤ μ v) ∧ (∀ v, v ∉ L → μ v = 0) ∧ ∑ v ∈ L, μ v = 1

/-- A deterministic online fractional traversal algorithm: the configuration it chooses after
having seen the updates `h` (online by construction: it is a function of the revealed prefix). -/
def FracAlg := List Update → List ℕ → ℝ

/-- `x` outputs a configuration on the current layer of every well-formed instance. -/
def Feasible (x : FracAlg) : Prop :=
  ∀ h, WellFormed h → IsConfig (layer h) (x h)

/-- `x` outputs a configuration on the current layer of every well-formed instance of width `≤ w`. -/
def FeasibleW (w : ℕ) (x : FracAlg) : Prop :=
  ∀ h, WellFormed h → HasWidth w h → IsConfig (layer h) (x h)

/-- `x_u`: the mass of the distribution `μ` (supported on `S`) in the subtree below `u`. -/
def nodeMass (S : Finset (List ℕ)) (μ : List ℕ → ℝ) (u : List ℕ) : ℝ :=
  ∑ v ∈ S, if u <+: v then μ v else 0

/-- All ancestors (prefixes) of the nodes of `S`. -/
def ancestors (S : Finset (List ℕ)) : Finset (List ℕ) :=
  S.biUnion (fun v => v.inits.toFinset)

/-- `OT(μ, ν) = ∑_u |μ_u - ν_u|` for distributions supported on `S`. -/
def transport (S : Finset (List ℕ)) (μ ν : List ℕ → ℝ) : ℝ :=
  ∑ u ∈ ancestors S, |nodeMass S μ u - nodeMass S ν u|

/-- The cost `∑_t OT(x(t), x(t+1))` of `x` on the instance `h`. -/
def cost (x : FracAlg) (h : List Update) : ℝ :=
  ∑ t ∈ Finset.range h.length,
    transport (layer (h.take t) ∪ layer (h.take (t + 1))) (x (h.take t)) (x (h.take (t + 1)))

/-- The nodes of the tree underlying the instance `h`. -/
def treeNodes (h : List Update) : Finset (List ℕ) :=
  (Finset.range (h.length + 1)).biUnion (fun t => ancestors (layer (h.take t)))

/-- `L`, the number of nodes of the underlying tree. -/
def numNodes (h : List Update) : ℕ := (treeNodes h).card

/-- `D`, the largest depth of a node in a layer of `h`. -/
def depth (h : List Update) : ℕ := (treeNodes h).sup List.length

/-- `(a, b)` overhead (CM25, Definition 5.1): `Cost ≤ a L + b D` on every instance. -/
def HasOverhead (a b : ℝ) (x : FracAlg) : Prop :=
  ∀ h, WellFormed h → cost x h ≤ a * (numNodes h : ℝ) + b * (depth h : ℝ)

/-- `C`-competitive for width `w`: `Cost ≤ C D` on every instance of width `≤ w`. -/
def Competitive (w : ℕ) (C : ℝ) (x : FracAlg) : Prop :=
  ∀ h, WellFormed h → HasWidth w h → cost x h ≤ C * (depth h : ℝ)

end

end CollectiveTreeExploration.Async.LB


