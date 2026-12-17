-- Prove2me | Definitions.hex_00.hex_c6.Def_OptCorrEqEFG_Game
-- name    : OptCorrEqEFG_Game
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:42:02.089966+00:00
-- url     : https://prove2.me/theorems/00c6fe74-0da4-5563-9723-71f5a6d2bf42
-- title:
--   Extensive-form games with chance nodes, perfect recall, histories, pure strategies and correlation plans
-- statement:
--   An $n$-player extensive-form game with chance nodes and imperfect information (Section 2, Appendix A) is a finite rooted tree. Every node is a leaf carrying a payoff vector $u(v)\in\mathbb Q^n$, a chance node, or a node of player $i$ in one of $i$'s information sets $I$; all nodes of $I$ have the action set $A(I)$.
--
--   1. **Well-formedness**: exactly one root, no cycles, leaves have no successors, the successors of a chance node carry nonnegative rational probabilities summing to $1$, each action of $A(I)\neq\emptyset$ labels exactly one successor of every node of $I$, and every information set is non-empty.
--   2. **History** $h_i(v)$: the sequence of pairs $(I,a)$ of player $i$'s information sets met on the path from the root to $v$ and the actions taken there; $\boldsymbol h(v)=(h_1(v),\dots,h_n(v))$; $h_i(I)=h_i(v)$ for $v\in I$.
--   3. **Perfect recall**: $h_i(u)=h_i(v)$ for all $u,v$ in the same information set of player $i$.
--   4. $I\preceq J$ if a node of $J$ is reachable (reflexively) from a node of $I$; $\mathbb 1_I[v]=1$ if $v$ is reachable from a node of $I$.
--   5. **Pure strategy** $\sigma_i$: an action $\sigma_i(I)\in A(I)$ at every information set of player $i$; profiles $\Sigma=\Sigma_1\times\dots\times\Sigma_n$; $\mathbb 1_\sigma[h]=1$ iff $\sigma(I)=a$ for every $(I,a)\in h$, and $\mathbb 1_{\boldsymbol\sigma}[v]=\prod_i\mathbb 1_{\sigma_i}[h_i(v)]$.
--   6. $P_C(v)$: the product of the chance probabilities on the path to $v$.
--   7. **Correlation plan** $\mu\in\Delta(\Sigma)$; $\mathbb E_\mu(U_i)=\sum_{\boldsymbol\sigma}\sum_{v\in\mathcal L}\mu(\boldsymbol\sigma)P_C(v)u_i(v)\mathbb 1_{\boldsymbol\sigma}[v]$ and $\mathbb E_\mu(\omega)=\sum_i\omega_i\mathbb E_\mu(U_i)$ for the linear objective $\omega(x)=\sum_i\omega_ix_i$.
--   8. $\boldsymbol\sigma[\beta]$: player $i$'s strategy replaced by $\sigma_i[\beta]$ (play the partial strategy $\beta$ on its domain, $\sigma_i$ elsewhere).
--
--   **Formalization Note** Players are $\mathrm{Fin}\,n$; information sets and actions are numbered $0,1,\dots$; the tree lives on a finite node type, each node knowing its kind and the labelled edge from its parent. Histories are lists of pairs of numbers. A correlation plan is a nonnegative function on $\Sigma$ with total mass $1$.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 2, pp. 7–8; Appendix A, pp. 23–25

import Mathlib

set_option autoImplicit false

namespace OptCorrEqEFG

open Classical

/-!
# Extensive-form games, histories, pure strategies and correlation plans

Cheval, Horn, Paul and Shirmohammadi, *On the Complexity of the Optimal Correlated Equilibria in
Extensive-Form Games*, arXiv:2507.11509v2: Section 2 (pp. 7–8) and Appendix A (pp. 23–25).

An `n`-player stochastic extensive-form game with imperfect information is a finite rooted tree.
Every inner node is a chance node (a fixed distribution with rational probabilities over its
successors) or belongs to one player, who picks an action leading deterministically to a unique
successor. Leaves carry a payoff vector in `ℚⁿ`. Each player's nodes are partitioned into
non-empty information sets, all of whose nodes have the same action set `A(I)`.

**Formalization Note.**
* Players are `Fin n` (the paper's `1, …, n`). Player `i`'s information sets are the indices
  `0, …, (acts i).length − 1`, and the actions at information set `I` are `0, …, |A(I)| − 1`
  with `|A(I)| = (acts i)[I]`; naming actions and information sets by numbers changes no instance.
* The tree is given on a finite node type `V` by the kind of each node and the edge into it:
  `inEdge v = some (u, inl q)` says that `u` is a chance node moving to `v` with probability `q`,
  `inEdge v = some (u, inr a)` that `u` is a player node whose action `a` leads to `v`, and
  `inEdge v = none` that `v` is the root. `WellFormed` states that this is a rooted tree as in the
  paper (exactly one root, acyclic, leaves have no successors, chance probabilities are
  nonnegative rationals summing to `1`, each action of `A(I)` labels exactly one successor of
  each node of `I`, and information sets and action sets are non-empty).
* The path from the root to a node is computed by following `inEdge` at most `card V` times; in
  a well-formed game (acyclic) this is the whole path.
* Histories are lists of pairs `(I, a)` of natural numbers (information set, action); `hist G i v`
  is the paper's `h_i(v)`, and a history tuple `𝒉 ∈ ℋ` is a function `Fin n → List (ℕ × ℕ)`.
* A pure strategy of player `i` is a dependent function choosing an action of `A(I)` at every
  information set `I`; profiles are `Prof G = Π i, Strat G i`, a finite type.
* A correlation plan `μ ∈ Δ(Σ)` is a function `Prof G → ℝ`, nonnegative with total mass `1`.
* Indicators `𝟙[·]` are the real numbers `ind p ∈ {0, 1}`.
-/

/-- The kind of a node: a leaf with its payoff vector, a chance node, or a node of player `i`
lying in that player's information set `I`. -/
inductive NodeKind (n : ℕ) where
  | leaf (u : Fin n → ℚ)
  | chance
  | player (i : Fin n) (I : ℕ)

/-- An `n`-player extensive-form game on the node type `V` (Section 2, pp. 7–8; Appendix A,
p. 23). `acts i` lists, for each information set `I` of player `i`, the number `|A(I)|` of its
actions. `kind v` is the kind of node `v` and `inEdge v` the edge from the parent of `v` into
`v` with its label (a chance probability `inl q` or an action `inr a`); `none` marks the root. -/
structure EFG (V : Type) where
  /-- the number of players -/
  n : ℕ
  /-- `(acts i)[I] = |A(I)|` for each information set `I` of player `i` -/
  acts : Fin n → List ℕ
  /-- the kind of each node -/
  kind : V → NodeKind n
  /-- the labelled edge from the parent, `none` at the root -/
  inEdge : V → Option (V × (ℚ ⊕ ℕ))

namespace EFG

variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)

/-- The number of information sets of player `i`. -/
def numInfo (i : Fin G.n) : ℕ := (G.acts i).length

/-- `|A(I)|`, the number of actions at information set `I` of player `i` (`0` if `I` is not an
information set of `i`). -/
def numAct (i : Fin G.n) (I : ℕ) : ℕ := (G.acts i).getD I 0

/-- `u` is a node of information set `I` of player `i`. -/
def InInfo (i : Fin G.n) (I : ℕ) (u : V) : Prop := G.kind u = NodeKind.player i I

/-- `v` is a leaf. -/
def IsLeaf (v : V) : Prop := ∃ u, G.kind v = NodeKind.leaf u

/-- `v` is a chance node. -/
def IsChance (v : V) : Prop := G.kind v = NodeKind.chance

/-- The set `𝓛` of leaves. -/
noncomputable def leaves : Finset V := Finset.univ.filter G.IsLeaf

/-- The payoff `u_i(v)` of player `i` at node `v` (meaningful at leaves; `0` elsewhere). -/
noncomputable def util (v : V) (i : Fin G.n) : ℝ :=
  match G.kind v with
  | NodeKind.leaf u => (u i : ℝ)
  | _ => 0

/-- The probability carried by the edge into `v` when it leaves a chance node (`0` otherwise). -/
noncomputable def edgeProb (v : V) : ℝ :=
  match G.inEdge v with
  | some (_, Sum.inl q) => (q : ℝ)
  | _ => 0

/-- **Well-formedness**: the data is a finite rooted tree as on pp. 7–8. -/
structure WellFormed : Prop where
  /-- exactly one node, the root, has no parent -/
  root_unique : ∃! r : V, G.inEdge r = none
  /-- the parent relation is acyclic -/
  acyclic : ∃ rank : V → ℕ, ∀ v u l, G.inEdge v = some (u, l) → rank u < rank v
  /-- leaves have no successors -/
  leaf_noChild : ∀ v u l, G.inEdge v = some (u, l) → ¬ G.IsLeaf u
  /-- the successors of a chance node carry nonnegative rational probabilities -/
  chance_label : ∀ v u l, G.inEdge v = some (u, l) → G.IsChance u → ∃ q : ℚ, l = Sum.inl q ∧ 0 ≤ q
  /-- the probabilities at a chance node sum to `1` -/
  chance_sum : ∀ u, G.IsChance u →
    ∑ v ∈ Finset.univ.filter (fun v => ∃ l, G.inEdge v = some (u, l)), G.edgeProb v = 1
  /-- a node of information set `I` of player `i`: `I` is an information set of `i`, `A(I)` is
  non-empty, every successor is labelled by an action of `A(I)`, and every action of `A(I)`
  labels exactly one successor -/
  player_node : ∀ u (i : Fin G.n) (I : ℕ), G.InInfo i I u →
    I < G.numInfo i ∧ 0 < G.numAct i I ∧
    (∀ v l, G.inEdge v = some (u, l) → ∃ a, l = Sum.inr a ∧ a < G.numAct i I) ∧
    (∀ a, a < G.numAct i I → ∃! v, G.inEdge v = some (u, Sum.inr a))
  /-- every information set is non-empty -/
  info_nonempty : ∀ (i : Fin G.n) (I : ℕ), I < G.numInfo i → ∃ u, G.InInfo i I u

/-- Follow `inEdge` at most `k` times: the list of `(ancestor, label of the edge taken there)`
from the root down to `v` (Appendix A.1, p. 24). -/
def pathAux : ℕ → V → List (V × (ℚ ⊕ ℕ))
  | 0, _ => []
  | k + 1, v =>
    match G.inEdge v with
    | none => []
    | some (u, l) => pathAux k u ++ [(u, l)]

/-- The path `v₀ → v₁ → ⋯ → v` from the root to `v`: each strict ancestor of `v` with the label
(probability or action) of the edge leaving it towards `v`. -/
def path (v : V) : List (V × (ℚ ⊕ ℕ)) := G.pathAux (Fintype.card V) v

/-- `u →* v`: `v` is reachable from `u` (`u = v` or `u` is an ancestor of `v`). -/
def Reaches (u v : V) : Prop := u = v ∨ ∃ l, (u, l) ∈ G.path v

/-- The history `h_i(v)` of player `i` at node `v` (Appendix A.1, p. 24): the pairs `(I, a)`
of information sets of player `i` met on the path from the root to `v` and the actions taken
there, in order. -/
def hist (i : Fin G.n) (v : V) : List (ℕ × ℕ) :=
  (G.path v).filterMap fun e =>
    match G.kind e.1, e.2 with
    | NodeKind.player j I, Sum.inr a => if j = i then some (I, a) else none
    | _, _ => none

/-- A history tuple `𝒉 = (h_1, …, h_n) ∈ ℋ = ℋ_1 × ⋯ × ℋ_n`. -/
abbrev HTuple : Type := Fin G.n → List (ℕ × ℕ)

/-- The complete history `𝒉(v) = (h_1(v), …, h_n(v))` of node `v`. -/
def histTuple (v : V) : G.HTuple := fun i => G.hist i v

/-- `P_C(v)`: the product of the chance probabilities on the path from the root to `v`
(`1` when the path meets no chance node), Appendix A.2, p. 25. -/
noncomputable def chanceProb (v : V) : ℝ :=
  ((G.path v).map fun e =>
    match G.kind e.1, e.2 with
    | NodeKind.chance, Sum.inl q => (q : ℝ)
    | _, _ => 1).prod

/-- **Perfect recall** (p. 8; Appendix A.1, p. 24): all nodes of an information set have the
same history of the player who owns it. -/
def PerfectRecall : Prop :=
  ∀ (i : Fin G.n) (I : ℕ) (u v : V), G.InInfo i I u → G.InInfo i I v → G.hist i u = G.hist i v

/-- `h_i(I)`: the history of player `i` at information set `I`, i.e. `h_i(v)` for a node `v ∈ I`
(all such nodes agree under perfect recall); `[]` if `I` has no node. -/
noncomputable def infoHist (i : Fin G.n) (I : ℕ) : List (ℕ × ℕ) :=
  if h : ∃ u, G.InInfo i I u then G.hist i (Classical.choose h) else []

/-- `𝟙_I[v]`: `v` is a descendant of (reachable from) some node of information set `I` of
player `i` (Appendix B.2, p. 26). -/
def BelowInfo (i : Fin G.n) (I : ℕ) (v : V) : Prop := ∃ u, G.InInfo i I u ∧ G.Reaches u v

/-- `I ⪯ J` for information sets of the same player `i`: some node of `J` is reachable from some
node of `I` (Appendix A, pp. 23–24; `→*` includes `u = v`, so `I ⪯ I`). -/
def InfoPrec (i : Fin G.n) (I J : ℕ) : Prop :=
  ∃ u v, G.InInfo i I u ∧ G.InInfo i J v ∧ G.Reaches u v

/-- A pure strategy of player `i` (Appendix A.2, p. 24): an action of `A(I)` at every
information set `I` of player `i`. -/
abbrev Strat (i : Fin G.n) : Type :=
  (I : Fin (G.numInfo i)) → Fin (G.numAct i I.val)

/-- A pure strategy profile `𝝈 = (σ_1, …, σ_n) ∈ Σ = Σ_1 × ⋯ × Σ_n`. -/
abbrev Prof : Type := (i : Fin G.n) → G.Strat i

/-- The action a pure strategy of player `i` plays at information set `I` (`none` if `I` is not
an information set of `i`). -/
def stratAct {i : Fin G.n} (σ : G.Strat i) (I : ℕ) : Option ℕ :=
  if h : I < G.numInfo i then some (σ ⟨I, h⟩).val else none

/-- `𝟙_σ[h] = 1`: the history `h` is consistent with the pure strategy `σ` of player `i`, i.e.
`σ(I) = a` for every pair `(I, a)` of `h` (Appendix A.2, p. 25). `𝟙_σ[v] = 𝟙_σ[h_i(v)]`. -/
def StratCons {i : Fin G.n} (σ : G.Strat i) (h : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ h, G.stratAct σ p.1 = some p.2

/-- `𝟙_𝝈[𝒉] = ∏_i 𝟙_{σ_i}[h_i]`: the history tuple `𝒉` is consistent with the profile `𝝈`. -/
def ProfConsH (σ : G.Prof) (h : G.HTuple) : Prop := ∀ i, G.StratCons (σ i) (h i)

/-- `𝟙_𝝈[v] = 1`: the path from the root to `v` is consistent with the profile `𝝈`. -/
def ProfCons (σ : G.Prof) (v : V) : Prop := G.ProfConsH σ (G.histTuple v)

/-- An indicator: `1` if `p` holds, `0` otherwise. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

/-- A correlation plan `μ ∈ Δ(Σ)` (Appendix A.2, p. 24): a probability distribution on pure
strategy profiles. -/
def IsPlan (μ : G.Prof → ℝ) : Prop := (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1

/-- The Dirac correlation plan on the pure profile `σ` (a *pure* correlation plan). -/
noncomputable def dirac (σ : G.Prof) : G.Prof → ℝ := fun τ => if τ = σ then 1 else 0

/-- `E_μ(U_i) = Σ_{𝝈 ∈ Σ} Σ_{v ∈ 𝓛} μ(𝝈) P_C(v) u_i(v) 𝟙_𝝈[v]` (Appendix A.2, p. 25). -/
noncomputable def expPay (μ : G.Prof → ℝ) (i : Fin G.n) : ℝ :=
  ∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i * ind (G.ProfCons σ v)

/-- `E_μ(ω)` for the linear objective `ω(x) = Σ_i ω_i x_i` (p. 8, p. 25): by linearity of
expectation, `Σ_i ω_i E_μ(U_i)`. -/
noncomputable def expObj (μ : G.Prof → ℝ) (ω : Fin G.n → ℚ) : ℝ :=
  ∑ i, (ω i : ℝ) * G.expPay μ i

/-- `σ_i[β]` for a partial strategy `β` with domain `D` (Appendix A.2, p. 24): play `β` on `D`
and `σ_i` elsewhere. The partial strategy is given by its values `β` on `D`; its values off `D`
are ignored. -/
noncomputable def override {i : Fin G.n} (σ β : G.Strat i) (D : ℕ → Prop) : G.Strat i :=
  fun I => if D I.val then β I else σ I

/-- `𝝈[β]`: the profile `𝝈` with player `i`'s strategy replaced by `τ`. -/
def deviate (σ : G.Prof) (i : Fin G.n) (τ : G.Strat i) : G.Prof := Function.update σ i τ

end EFG

end OptCorrEqEFG


