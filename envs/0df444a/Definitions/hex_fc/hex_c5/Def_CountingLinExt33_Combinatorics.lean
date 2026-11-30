-- Prove2me | Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
-- name    : CountingLinExt33_Combinatorics
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T03:13:24.095827+00:00
-- url     : https://prove2.me/theorems/fcc5b70f-2157-5529-a58f-4b7d42a6bdbb
-- title:
--   Width, chains, induced extension counts, partial patterns, states of the deadline DP, the flow decomposition and star blocks
-- statement:
--   Throughout, $P=(V,<_P)$ is a poset on $V=\{0,\dots,n-1\}$ and $B\subseteq V$. This item extends the published definitions of the paper's basic objects (antichains, ideals of an induced subposet $\mathcal I(P[U])$, the core $X=V\setminus B$, the sets $D_v=\{x\in X: x<_Pv\}$ and $S_v=\{x\in X: v<_Px\}$, $Y=\bigcup_{v\in B}S_v$, patterns, compatible patterns, $P_g$, and the weighted deadline dynamic program).
--
--   **Order-theoretic notions.**
--   - The **dual poset** $(V,>_P)$.
--   - $\Lambda=\bigcup_{v\in B}D_v$, the core elements below some element of $B$.
--   - $\mathrm{width}(P)$, the maximum size of an antichain; a **maximum antichain** is an antichain of size $\mathrm{width}(P)$.
--   - A **chain** is a set in which any two distinct elements are comparable.
--   - $\max_P(I)$, the set of maximal elements of $I$.
--   - $e(P[U])$, the number of linear extensions of the induced subposet on $U$: the bijections $\sigma:U\to\{0,\dots,|U|-1\}$ with $x<_Py\Rightarrow\sigma(x)<\sigma(y)$.
--
--   **Patterns.**
--   - The **active** elements are the $v\in B$ with $S_v\neq\varnothing$. A **partial pattern on $T$** chooses $g(v)\in S_v$ for $v\in T$ and is undefined elsewhere; it is **acyclic** if $P$ together with the relations $g(v)<y$ for $y\in S_v\setminus\{g(v)\}$, $v\in T$, has no directed cycle.
--   - A linear order $\pi$ **places $g(v)$ first among $S_v$** if $\pi(g(v))\le\pi(z)$ for all $z\in S_v$, for every $v$ on which $g$ is defined.
--   - $M_c(g)=|\{v\in B:\delta(v)=c\}|$ for a deadline $c\in Y\cup\{\infty\}$, where $\delta(v)=g(v)$ if $S_v\neq\varnothing$ and $\delta(v)=\infty$ otherwise.
--
--   **States of the deadline dynamic program.** For a compatible pattern $g$, the **states** are the pairs $(I,q)$ that can be reached from the initial state $(\varnothing,(A_c(\varnothing))_c)$ by a sequence of transitions. The **total number of states** is the sum of the numbers of states over all compatible patterns; $N_0$ is the number of compatible patterns; and the **deadline count** is the sum over all compatible patterns of the total weight of $n$-step paths from the initial state to the terminal state $(X,0)$.
--
--   The **tuple sum** is
--   $$\mathrm{stateSum}(b,s)=\sum_{m_0+\dots+m_s=b}(m_0+1)\prod_{i=1}^{s}(m_i+2),$$
--   the sum over nonnegative integer tuples.
--
--   **Flow decomposition and star blocks.** Let $G$ be a simple graph on $V$.
--   - A map $f$ is a **star map on $C$** if for every $v\in C$: $f(v)\in C$, $vf(v)\in E(G)$, $f(v)\neq v$; and $|f^{-1}(u)\cap C|\le 5$ for every $u\in C$ (condition (ii) of Lemma 6).
--   - $(B,R,C,f)$ is a **flow decomposition** of $G$ if $V=B\sqcup R\sqcup C$, $B$ is independent, $R=N_G(B)$, $|B|\ge 5|R|$, and $f$ is a star map on $C$.
--   - A **star block** is a set $S$ with $2\le|S|\le 6$ containing a vertex adjacent to all other vertices of $S$, i.e. $G[S]$ contains a spanning star with $1$ to $5$ leaves. A **star partition** of $C$ is a family of pairwise disjoint star blocks with union $C$.
--   - For a family of blocks, $J=\prod_i|\mathcal I(P[C_i])|$.
--
--   **Formalization Note** The ground set is `Fin n` and a poset is a term `P : PartialOrder (Fin n)`. A pattern is a function `g : Fin n → Option (Fin n)`; `none` is the deadline $\infty$ and is the value of an undefined choice. A state is counted in `dpStates` when some path length gives it positive path weight; all transition weights are positive, so this is reachability. The sums over compatible patterns are taken over the subtype of compatible functions (`patternSum`).
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §2 p. 2; §3.1–§3.4 pp. 2–6; Lemma 6 p. 7; Lemma 7 p. 8; §5 p. 9

import Mathlib
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders

set_option autoImplicit false

/-!
# Chains, width, induced extension counts, DP states, partial patterns, and star decompositions

Keigo Oka, *Counting Linear Extensions Faster than `2^n`*, STOC 2027 submission #725 (October 2026):
§2 (p. 2), §3.1–§3.4 (pp. 2–6), §4 (pp. 7–9), §5 (pp. 9–10).

**Formalization Note.**
* The ground set is `Fin n` and a poset is a term `P : PartialOrder (Fin n)`, as in the published
  `CountingLinExt33.Main` definitions (`Antichain`, `IdealOn`, `idealCount`, `core`, `predecessors`,
  `successors`, `upperCore`, `IsPattern`, `augmented`, `Compatible`, `patternOrder`, `DPState`,
  `dpInitial`, `dpTerminal`, `dpPaths`, `extensionCount`, `comparability`, `graphNeighbors`),
  which this file extends. A pattern is a function `g : Fin n → Option (Fin n)`; `g v = none`
  encodes the deadline `∞` and is forced outside the elements of `B` that have a core successor.
* `dpStates`: the states of the deadline dynamic program for a pattern `g` are the pairs `(I, q)`
  reached from the initial state by a sequence of transitions, i.e. those with positive path weight
  for some path length.
* A star block is a vertex set of size `2` to `6` with a vertex adjacent to all others, i.e. a set
  whose induced subgraph contains a spanning star with `1` to `5` leaves.
-/

namespace CountingLinExt33

open CountingLinExt33.Main

/-- The dual poset `(V, >_P)` (§3.2, p. 3). -/
@[instance_reducible] def dualOrder {n : ℕ} (P : PartialOrder (Fin n)) : PartialOrder (Fin n) where
  le a b := P.le b a
  lt a b := P.lt b a
  le_refl a := P.le_refl a
  le_trans _ _ _ h₁ h₂ := P.le_trans _ _ _ h₂ h₁
  lt_iff_le_not_ge a b := P.lt_iff_le_not_ge b a
  le_antisymm _ _ h₁ h₂ := P.le_antisymm _ _ h₂ h₁

/-- `Λ = ⋃_{v ∈ B} D_v`: the core elements below some element of `B` (§3.2, p. 3). -/
noncomputable def lowerCore {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n)) :
    Finset (Fin n) :=
  B.biUnion (predecessors P B)

/-- `width(P)`: the maximum size of an antichain (§3.1, p. 3). -/
noncomputable def width {n : ℕ} (P : PartialOrder (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (Antichain P)).sup Finset.card

/-- A maximum antichain: an antichain of size `width(P)`. -/
def IsMaximumAntichain {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n)) : Prop :=
  Antichain P B ∧ B.card = width P

/-- A chain: any two distinct elements are comparable. -/
def IsChainSet {n : ℕ} (P : PartialOrder (Fin n)) (c : Finset (Fin n)) : Prop :=
  ∀ u ∈ c, ∀ v ∈ c, u ≠ v → P.lt u v ∨ P.lt v u

/-- `max_P(I)`: the maximal elements of `I` (§2, p. 2). -/
noncomputable def maxElems {n : ℕ} (P : PartialOrder (Fin n)) (I : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact I.filter (fun v => ∀ w ∈ I, ¬ P.lt v w)

/-- `e(P[U])`: the number of linear extensions of the induced subposet on `U`, counted as the
bijections from `U` onto `{0, …, |U| − 1}` that are strictly increasing along `<_P` (§2, §3.1). -/
noncomputable def inducedExtensionCount {n : ℕ} (P : PartialOrder (Fin n)) (U : Finset (Fin n)) :
    ℕ :=
  Nat.card {σ : U ≃ Fin U.card // ∀ x y : U, P.lt x.1 y.1 → σ x < σ y}

/-- The elements of `B` that have a core successor, i.e. those on which a pattern makes a choice. -/
noncomputable def active {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact B.filter (fun v => (successors P B v).Nonempty)

/-- A partial pattern on `T`: `g` chooses an element of `S_v` for every `v ∈ T` and is undefined
(`none`) elsewhere (§3.2, p. 4, "partial assignment"). -/
def IsPartialPattern {n : ℕ} (P : PartialOrder (Fin n)) (B T : Finset (Fin n))
    (g : Fin n → Option (Fin n)) : Prop :=
  ∀ v, (v ∈ T → ∃ y ∈ successors P B v, g v = some y) ∧ (v ∉ T → g v = none)

/-- The relation `P` augmented with the relations (4) of `g` is acyclic. -/
def AugAcyclic {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) : Prop :=
  ∀ x, ¬ Relation.TransGen (augmented P B g) x x

/-- The linear order `π` places `g(v)` first among `S_v` for every `v ∈ B` with `S_v ≠ ∅`
(§3.2, p. 4). -/
def PlacesFirst {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (π : Fin n ≃ Fin (Fintype.card (Fin n))) : Prop :=
  ∀ v ∈ B, ∀ y, g v = some y → ∀ z ∈ successors P B v, π y ≤ π z

/-- `M_c(g) = |{v ∈ B : δ(v) = c}|`, the multiplicity of the deadline `c` (`none` is `∞`);
`M_y` for `y ∈ Y` (§3.2, p. 4) and `M_∞` (§3.4, p. 5). -/
noncomputable def patternMult {n : ℕ} (B : Finset (Fin n)) (g : Fin n → Option (Fin n))
    (c : Option (Fin n)) : ℕ := by
  classical
  exact (B.filter (fun v => g v = c)).card

/-- The states of the deadline dynamic program of the pattern `g`: the pairs `(I, q)` reached from
the initial state by transitions (§3.3, pp. 4–5). -/
noncomputable def dpStates {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (h : Compatible P B g) : Finset (DPState n) := by
  classical
  exact Finset.univ.filter (fun s => ∃ l : ℕ, 0 < dpPaths P B g h l s)

/-- The sum `∑_g F(g)` over all compatible patterns `g`. -/
noncomputable def patternSum {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (F : (g : Fin n → Option (Fin n)) → Compatible P B g → ℕ) : ℕ := by
  classical
  exact ∑ g : {g : Fin n → Option (Fin n) // Compatible P B g}, F g.1 g.2

/-- The number of compatible patterns (`N_0` of §3.2, p. 4). -/
noncomputable def numCompatible {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n)) : ℕ :=
  patternSum P B (fun _ _ => 1)

/-- The total number of states of the deadline dynamic program over all compatible patterns
(§3.4, p. 6; §5, p. 9). -/
noncomputable def totalStates {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n)) : ℕ :=
  patternSum P B (fun g h => (dpStates P B g h).card)

/-- The total weight of the `n`-step paths of the deadline dynamic program from the initial state to
the terminal state `(X, 0)`, summed over all compatible patterns (§3.3, p. 5). -/
noncomputable def deadlineCount {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n)) : ℕ :=
  patternSum P B (fun g h => dpPaths P B g h n (dpTerminal B))

/-- `∑_{m_0 + ⋯ + m_s = b} (m_0 + 1) ∏_{i=1}^{s} (m_i + 2)`, the sum over nonnegative integer tuples
in (7) (§3.4, p. 6). -/
def stateSum (b s : ℕ) : ℕ :=
  ∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, (m 0 + 1) * ∏ i : Fin s, (m i.succ + 2)

/-- Condition (ii) of Lemma 6 (p. 7): `f` maps `C` to `C` along edges of `G`, has no fixed point,
and every element of `C` has at most five preimages in `C`. -/
def IsStarMap {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (f : Fin n → Fin n) : Prop :=
  (∀ v ∈ C, f v ∈ C ∧ G.Adj v (f v) ∧ f v ≠ v) ∧
    ∀ u ∈ C, (C.filter (fun v => f v = u)).card ≤ 5

/-- The decomposition of Lemma 6 (p. 7): `V = B ⊔ R ⊔ C` with `B` independent, `R = N_G(B)`,
`|B| ≥ 5 |R|`, and a map `f` on `C` as in condition (ii). -/
structure IsFlowDecomposition {n : ℕ} (G : SimpleGraph (Fin n)) (B R C : Finset (Fin n))
    (f : Fin n → Fin n) : Prop where
  disjoint_BR : Disjoint B R
  disjoint_BC : Disjoint B C
  disjoint_RC : Disjoint R C
  cover : B ∪ R ∪ C = Finset.univ
  independent : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v
  neighborhood : R = graphNeighbors G B
  card_le : 5 * R.card ≤ B.card
  starMap : IsStarMap G C f

/-- A star block (Lemma 7, p. 8): between `2` and `6` vertices, one of which (the center) is
adjacent to all the others. -/
def IsStarBlock {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  2 ≤ S.card ∧ S.card ≤ 6 ∧ ∃ c ∈ S, ∀ v ∈ S, v ≠ c → G.Adj c v

/-- A partition of `C` into star blocks (Lemma 7, p. 8). -/
def IsStarPartition {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (blocks : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ blocks, IsStarBlock G S) ∧
    (∀ S ∈ blocks, ∀ T ∈ blocks, S ≠ T → Disjoint S T) ∧
    blocks.biUnion id = C

/-- `J_C = ∏_i |I(P[C_i])|` for a family of blocks (Lemma 7, p. 8). -/
noncomputable def blockIdealProduct {n : ℕ} (P : PartialOrder (Fin n))
    (blocks : Finset (Finset (Fin n))) : ℕ :=
  ∏ S ∈ blocks, idealCount P S

end CountingLinExt33


