-- Prove2me | Definitions.hex_7e.hex_9c.Def_RazborovPerm_Random
-- name    : RazborovPerm_Random
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:05.898645+00:00
-- url     : https://prove2.me/theorems/7e9c7d22-4f46-5acc-a6b6-5a363f165277
-- title:
--   Random graphs $E_+$ and $E_-=E(h)$ (23), independent families, $T^b$ and forests
-- statement:
--   1. $E_+$ is a random perfect matching, each of the $m!$ perfect matchings having probability $1/m!$.
--   2. For $h:V\cup W\to\{0,1\}$, $E(h)=\{(v_i,w_j)\mid h(v_i)=h(w_j)\}$ (23); $h$ is uniform over the $2^{2m}$ such maps and $E_-=E(h)$.
--   3. A family $T\subseteq B_n$ is independent if $E_1\not\subseteq E_2$ for any two distinct $E_1,E_2\in T$.
--   4. $T^b=\{E\in T\mid\forall E'\in T\,(E'\subseteq E\Rightarrow E'=E)\}$.
--   5. A graph $E$ is a forest if, as a graph on $V\cup W$, it contains no cycle.
--
--   **Formalization Note** Probabilities are counting ratios in $\mathbb R$. $E_+$ is the graph $\{(i,\sigma(i))\}$ of a uniform permutation $\sigma\in S_m$ ($\sigma\mapsto$ graph is a bijection onto the perfect matchings); $V\cup W$ is `Fin m ⊕ Fin m`.
-- source:
--   Razborov, Math. Notes 37 (1985), Sec. 3, (23), pp. 489–490

import Mathlib
import Definitions.hex_41.hex_94.Def_RazborovPerm_Permanent

set_option autoImplicit false

/-!
# Random graphs `E₊`, `E₋ = E(h)`, independent sets, `Tᵇ`, forests

Razborov, Math. Notes 37 (1985), Sec. 3, pp. 489–490, (23).

Probabilities are counting ratios in `ℝ`: `E₊` is uniform on the `m!` perfect matchings, written
as the graph `{(i, σ i)}` of a uniform permutation `σ ∈ Sₘ` (a bijection `Sₘ → Par*`); `h` is
uniform on the `2^{2m}` maps `V ∪ W → {0, 1}`, with `V ∪ W` the type `Fin m ⊕ Fin m`
(`Sum.inl i = vᵢ`, `Sum.inr j = wⱼ`).
-/

namespace RazborovPerm

/-- The perfect matching `{e_{iσ(i)}}` of a permutation `σ`. -/
def permGraph {m : ℕ} (σ : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.image fun i => (i, σ i)

/-- `P[E₊ ∈ X]` for `E₊` uniform on `Par*` (each perfect matching with probability `1/m!`). -/
noncomputable def probPlus (m : ℕ) (X : Set (Finset (Fin m × Fin m))) : ℝ :=
  (Nat.card {σ : Equiv.Perm (Fin m) // permGraph σ ∈ X} : ℝ) / (m.factorial : ℝ)

/-- `E(h) = {(vᵢ, wⱼ) | h(vᵢ) = h(wⱼ)}` (23). -/
def edgeGraph {m : ℕ} (h : Fin m ⊕ Fin m → Bool) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun e => h (Sum.inl e.1) = h (Sum.inr e.2)

/-- `P[E₋ ∈ X]` for `E₋ = E(h)`, `h` uniform on `H = {0,1}^{V ∪ W}` (probability `2^{−2m}` each). -/
noncomputable def probMinus (m : ℕ) (X : Set (Finset (Fin m × Fin m))) : ℝ :=
  (Nat.card {h : Fin m ⊕ Fin m → Bool // edgeGraph h ∈ X} : ℝ) / (2 : ℝ) ^ (2 * m)

/-- `T ⊆ Bₙ` is independent: no two distinct members are comparable by inclusion. -/
def IsIndependent {α : Type*} (T : Set (Finset α)) : Prop :=
  IsAntichain (· ⊆ ·) T

/-- `Tᵇ = {E ∈ T | ∀ E' ∈ T (E' ⊆ E → E' = E)}`, the inclusion-minimal members of `T`. -/
def minimalMembers {α : Type*} (T : Set (Finset α)) : Set (Finset α) :=
  {E | E ∈ T ∧ ∀ E' ∈ T, E' ⊆ E → E' = E}

/-- The bipartite graph `E` as a simple graph on `V ∪ W = Fin m ⊕ Fin m`: `vᵢ ~ wⱼ` iff
`e_{ij} ∈ E`. -/
def toSimpleGraph {m : ℕ} (E : Finset (Fin m × Fin m)) : SimpleGraph (Fin m ⊕ Fin m) :=
  SimpleGraph.fromRel fun a b => ∃ i j, a = Sum.inl i ∧ b = Sum.inr j ∧ (i, j) ∈ E

/-- `E` is a forest: its graph on `V ∪ W` contains no cycle. -/
def IsForest {m : ℕ} (E : Finset (Fin m × Fin m)) : Prop :=
  (toSimpleGraph E).IsAcyclic

end RazborovPerm


