-- Prove2me | Definitions.hex_41.hex_a4.Def_FTInterfacesQLDPC_FailureTree
-- name    : FTInterfacesQLDPC_FailureTree
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:07.730148+00:00
-- url     : https://prove2.me/theorems/41a4e5af-7a66-527e-a0fb-cedfb7689a9a
-- title:
--   The failure process $X_v\in\{0,1,2\}$ on a perfect binary tree, antichains and node weight
-- statement:
--   The probabilistic model of Section 5.5.
--
--   **Tree.** The perfect binary tree of depth $z-1$ has nodes $v=(i,j_1,\dots,j_y)$, $0\le y\le z-1$, $j_k\in\{0,1\}$, with a fixed root label $i$. $\mathscr C(v)$ is the set of descendants of $v$ (including $v$), $\tilde{\mathscr C}(v)$ the set of its ancestors (including $v$), and $v^{(-b)}=(i,j_1,\dots,j_{y-b})$.
--
--   **Failure process.** Every node fails independently with probability $q_v$. $X_v=2$ if some strict ancestor of $v$ failed, $X_v=1$ if no strict ancestor failed and $v$ failed, and $X_v=0$ otherwise. Equivalently (eqs. (137)–(141)): the root is $1$ with probability $q_{\rm root}$ and $0$ otherwise; a node whose parent is $0$ is $1$ with probability $q_v$, independently of the other nodes; a node whose parent is $1$ or $2$ is $2$. The hypotheses of Section 5.5 are
--   $$q_v\le\bar\delta^{2^{z-y}}\ \text{ for a node at depth } y,\qquad 0<\bar\delta\le\tfrac12 .$$
--   Conditional probabilities $\Pr(\cdot\mid E)=\Pr(\cdot\cap E)/\Pr(E)$ are set to $0$ when $\Pr(E)=0$.
--
--   **Antichains and node weight.** A set $T$ of nodes satisfies eq. (151) if no node of $T$ is a descendant of another. For $v\in T$, $S_b(v)=\{v'\in T\mid v'\notin\mathscr C(v^{(-b)})\}$ and $f(v)=\min\{b>0: |S_b(v)|<|T|-1\}$ (eqs. (153)–(154)). The node weight $W(T)$ is the number of leaves having an ancestor in $T$ (Definition 39).
--
--   This model bounds the probability that a set of output blocks of the interface is corrupted.
--
--   **Formalization Note** A node is a depth $y<z$ with a bit string of length $y$. Probabilities are finite sums over the failure patterns. The minimum defining $f(v)$ is taken over $1\le b\le y$; it exists whenever $|T|>1$ and $T$ satisfies eq. (151).
-- source:
--   arXiv:2602.16948v2, Section 5.5, pp. 51-53 (eqs. (134)-(141)), p. 55 (eqs. (151)-(154)), p. 58 (Definition 39)

import Mathlib

/-!
# The failure process on a perfect binary tree (Section 5.5)

Christandl, Fawzi, Goswami, *Fault-tolerant interfaces for quantum LDPC codes*,
arXiv:2602.16948v2, Section 5.5 (pp. 51–58): nodes, descendants `C(v)` (eq. (134)), ancestors
`C̃(v)` (eq. (135)), `v^{(-b)}` (eq. (136)), the random variables `X_v ∈ {0, 1, 2}`
(eqs. (137)–(141)), the antichain condition (151), the sets `S_b(v)` and the index `f(v)`
(eqs. (153)–(154)), and the node weight `W(T)` (Definition 39).

Model. A node at depth `y ∈ {0, …, z - 1}` is `(i, j₁, …, j_y)` with the root label `i` fixed:
here the pair `(y, (j₁, …, j_y))`. Every node `v` carries an independent failure bit `B_v` with
`Pr(B_v = 1) = q v`. Then `X_v = 2` if some strict ancestor of `v` failed, `X_v = 1` if no strict
ancestor failed and `B_v = 1`, and `X_v = 0` otherwise. This is the sequential description of
p. 52: the root is `1` with probability `q root`; a node whose parent is `0` is `1` with
probability `q v` independently of the other nodes; a node whose parent is `1` or `2` is `2`.
Probabilities are finite sums over the `2^{#nodes}` failure patterns.
-/

namespace FTInterfacesQLDPC

/-- Nodes of the perfect binary tree of depth `z - 1`: a depth `y < z` and the bits
`j₁, …, j_y`. -/
abbrev Node (z : ℕ) := Σ y : Fin z, (Fin y → Bool)

namespace Node

variable {z : ℕ}

/-- `u ∈ C̃(v)`, equivalently `v ∈ C(u)`: `u` is `v` or an ancestor of `v` (its bits are a prefix
of the bits of `v`). -/
def AncOrSelf (u v : Node z) : Prop :=
  (u.1 : ℕ) ≤ v.1 ∧ ∀ (k : ℕ) (h₁ : k < u.1) (h₂ : k < v.1), u.2 ⟨k, h₁⟩ = v.2 ⟨k, h₂⟩

/-- `u` is a strict ancestor of `v`. -/
def StrictAnc (u v : Node z) : Prop := AncOrSelf u v ∧ u ≠ v

/-- Eq. (136): `v^{(-b)} = (i, j₁, …, j_{y-b})`, the `b`-th ancestor of `v` (the root if
`b ≥ y`). -/
def anc (b : ℕ) (v : Node z) : Node z :=
  ⟨⟨v.1 - b, lt_of_le_of_lt (Nat.sub_le _ _) v.1.2⟩,
    fun k => v.2 ⟨k, lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩⟩

/-- `v` is a leaf (depth `z - 1`). -/
def IsLeaf (v : Node z) : Prop := (v.1 : ℕ) = z - 1

end Node

open Classical in
/-- Probability weight of the failure pattern `ω` (independent failures, `Pr(B_v = 1) = q v`). -/
noncomputable def patternWeight {z : ℕ} (q : Node z → ℝ) (ω : Node z → Bool) : ℝ :=
  ∏ v, if ω v then q v else 1 - q v

open Classical in
/-- `X_v ∈ {0, 1, 2}` for the failure pattern `ω`. -/
noncomputable def Xval {z : ℕ} (ω : Node z → Bool) (v : Node z) : ℕ :=
  if ∃ u, Node.StrictAnc u v ∧ ω u = true then 2 else if ω v then 1 else 0

open Classical in
/-- Probability of an event (a set of failure patterns). -/
noncomputable def treePr {z : ℕ} (q : Node z → ℝ) (A : (Node z → Bool) → Prop) : ℝ :=
  ∑ ω, if A ω then patternWeight q ω else 0

/-- Conditional probability `Pr(A | E) = Pr(A ∩ E) / Pr(E)`, with the convention
`Pr(A | E) = 0` when `Pr(E) = 0` (real division by zero). -/
noncomputable def treeCondPr {z : ℕ} (q : Node z → ℝ) (A E : (Node z → Bool) → Prop) : ℝ :=
  treePr q (fun ω => A ω ∧ E ω) / treePr q E

/-- The event `{X_v ∈ {1, 2} for all v ∈ T}`. -/
def AllCorrupted {z : ℕ} (T : Finset (Node z)) (ω : Node z → Bool) : Prop :=
  ∀ v ∈ T, Xval ω v = 1 ∨ Xval ω v = 2

/-- The event `E = {X_v = 0 for all v ∈ S}`. -/
def AllZero {z : ℕ} (S : Finset (Node z)) (ω : Node z → Bool) : Prop :=
  ∀ v ∈ S, Xval ω v = 0

/-- Eq. (151): no two distinct nodes of `T` are in ancestor/descendant relation. -/
def IsTreeAntichain {z : ℕ} (T : Finset (Node z)) : Prop :=
  ∀ v₁ ∈ T, ∀ v₂ ∈ T, v₁ ≠ v₂ → ¬ Node.AncOrSelf v₂ v₁

open Classical in
/-- Eq. (153): `S_b(v) = {v' ∈ T | v' ∉ C(v^{(-b)})}`. -/
noncomputable def Sset {z : ℕ} (T : Finset (Node z)) (b : ℕ) (v : Node z) : Finset (Node z) :=
  T.filter fun v' => ¬ Node.AncOrSelf (Node.anc b v) v'

/-- Eq. (154): `f(v) = min{b > 0 : |S_b(v)| < |T| - 1}` (over `b ≤ y`, the depth of `v`). -/
noncomputable def fIndex {z : ℕ} (T : Finset (Node z)) (v : Node z) : ℕ :=
  sInf {b | 0 < b ∧ b ≤ (v.1 : ℕ) ∧ (Sset T b v).card < T.card - 1}

open Classical in
/-- Definition 39 (node weight): the number of leaves having an ancestor (or themselves) in
`T`. -/
noncomputable def nodeWeight {z : ℕ} (T : Finset (Node z)) : ℕ :=
  (Finset.univ.filter fun ℓ : Node z => ℓ.IsLeaf ∧ ∃ u ∈ T, Node.AncOrSelf u ℓ).card

/-- The hypotheses of Section 5.5 on the failure probabilities: `0 ≤ q v` and
`q v ≤ δ̄^{2^{z-y}}` for a node `v` at depth `y` (`τ_{r-y} ≤ δ̄^{2^{z-y}}`, the root included), with
`0 < δ̄ ≤ 1/2`. -/
def TreeHyp {z : ℕ} (q : Node z → ℝ) (δbar : ℝ) : Prop :=
  0 < δbar ∧ δbar ≤ 1 / 2 ∧ ∀ v : Node z, 0 ≤ q v ∧ q v ≤ δbar ^ (2 ^ (z - (v.1 : ℕ)))

end FTInterfacesQLDPC


