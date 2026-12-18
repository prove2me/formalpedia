-- Prove2me | Definitions.hex_e7.hex_c4.Def_EqualPay_Model
-- name    : EqualPay_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:33.13949+00:00
-- url     : https://prove2.me/theorems/e7c498fc-5787-5359-a59b-111415213170
-- title:
--   Instances, utilities, equilibria (NE, subset and dropout stability), contracts, equal-pay and γ-equal-pay, α^eq, A(S), S|G, α|G, best-equilibrium optima
-- statement:
--   An **instance** $\langle A,\{T_i\},f,c\rangle$ has agents $A=[n]$, actions $T=[m]$ with an owner map (the action sets $T_i$ are the owner's fibres, pairwise disjoint), a reward function $f:2^T\to\mathbb R$ and costs $c_j$; $c(S)=\sum_{j\in S}c_j$. For a profile $S\subseteq T$: $S_i=S\cap T_i$, $S_{-i}=S\setminus S_i$, $A(S)=\{i: S_i\neq\emptyset\}$, $S|_G$ the actions of $S$ of agents in $G$, $T|_G$ all actions of agents in $G$. For a real share vector $\alpha$: $u_i(\alpha,S)=\alpha_i f(S)-c(S_i)$, $u_P(\alpha,S)=(1-\sum_i\alpha_i)f(S)$; $S\in NE(\alpha)$ iff no agent gains by switching to any $S_i'\subseteq T_i$; **subset stable** (Definition 2.2) iff no agent gains by switching to a subset of $S_i$; **dropout stable** (Definition 2.5) iff $\alpha_i f(S)-c(S_i)\ge\alpha_i f(S_{-i})$ for all $i$. **Standing assumptions**: `IsStandard` ($c\ge0$, $f$ monotone, $f(\emptyset)=0$) and `IsValid` (also $f\le1$); **binary actions**: $|T_i|=1$ for all $i$. A **contract** is $\alpha\in[0,1]^A$; an **Appendix B contract** also has $\sum_i\alpha_i\le1$. **Equal-pay** (Definition 2.1): $\alpha_i=\alpha_j$ whenever both are non-zero; **γ-equal-pay** (Definition A.1): $\alpha_i\le\gamma\alpha_j$ for non-zero $\alpha_i\ge\alpha_j$; **single-agent**: at most one non-zero payment. $\alpha^{eq}(t,G)$ pays $t$ on $G$, $\alpha|_G$ is $\alpha$ times $1[i\in G]$. The **best-equilibrium value** of $\alpha$ is $\sup_{S\in NE(\alpha)}u_P(\alpha,S)$; an algorithm's output is worth that if it is a contract and $0$ otherwise. $OPT_{unc}$, $OPT_{eq}$, $OPT_{\gamma\text{-eq}}$ are the suprema of $u_P(\alpha,S)$ over contracts (resp. equal-pay, γ-equal-pay contracts) $\alpha$ and $S\in NE(\alpha)$ (Definition 5.1). The **demand set** $D_f(p)$ is the set of maximizers of $f(S)-\sum_{j\in S}p_j$.
--
--   **Formalization Note** Equilibrium notions take any real share vector (Lemma 2.3 uses $2\alpha$, Lemma 2.6 $\gamma\alpha|_{A'}$); being a contract is a separate predicate. The optima are real `sSup`s of sets that contain $u_P(0,\emptyset)=0$ and are bounded above, so they are the paper's maxima whenever those exist.
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, §2.1, pp. 9–10; Definitions 2.1, 2.2, 2.5 (pp. 10–11), A.1 (p. 31), 5.1 (p. 22)

import Mathlib

set_option autoImplicit false

namespace EqualPay

/-- **An instance of the multi-agent combinatorial-actions model** `⟨A, {T_i}, f, c⟩` (Feldman, Gal-Tzur,
Ponitka, Schlesinger, *Equal-Pay Contracts*, arXiv:2601.15478v2, §2.1, p. 9): agents `A = Fin n`, actions
`T = Fin m`, the agent `owner j` who owns action `j` (so the action sets `T_i = owner⁻¹(i)` are pairwise
disjoint and `T` is their disjoint union), the reward (success probability) function `f : 2^T → ℝ` and the
action costs `c_j`.

**Formalization Note** The standing assumptions of p. 9 (costs `c_j ≥ 0`, `f` monotone with `f(∅) = 0`,
`f ≤ 1`) are not fields; they are the predicates `IsStandard` and `IsValid` below, which every theorem binds. -/
structure Instance (n m : ℕ) where
  /-- The agent owning each action. -/
  owner : Fin m → Fin n
  /-- The reward function `f : 2^T → ℝ`. -/
  f : Finset (Fin m) → ℝ
  /-- The cost of each action. -/
  c : Fin m → ℝ

variable {n m : ℕ}

namespace Instance

variable (I : Instance n m)

/-- The action set `T_i` of agent `i`. -/
def actions (i : Fin n) : Finset (Fin m) := Finset.univ.filter fun j => I.owner j = i

/-- `S_i = S ∩ T_i`, the actions of agent `i` in the profile `S ⊆ T`. -/
def part (S : Finset (Fin m)) (i : Fin n) : Finset (Fin m) := S.filter fun j => I.owner j = i

/-- `S_{−i}`, the actions of all agents other than `i` in the profile `S`. -/
def rest (S : Finset (Fin m)) (i : Fin n) : Finset (Fin m) := S.filter fun j => I.owner j ≠ i

/-- The additive cost `c(S) = Σ_{j ∈ S} c_j` (so `c(∅) = 0`). -/
def cost (S : Finset (Fin m)) : ℝ := ∑ j ∈ S, I.c j

/-- `A(S) = {i ∈ A | S_i ≠ ∅}`, the agents taking at least one action in `S` (p. 10). -/
def agentsOf (S : Finset (Fin m)) : Finset (Fin n) := Finset.univ.filter fun i => (I.part S i).Nonempty

/-- `S|G`: the actions of `S` taken by agents in `G` (every agent outside `G` takes `∅`) (p. 10). -/
def restrictAgents (S : Finset (Fin m)) (G : Finset (Fin n)) : Finset (Fin m) :=
  S.filter fun j => I.owner j ∈ G

/-- `T|G`: every agent of `G` takes all of its actions, every other agent takes none. -/
def fullProfile (G : Finset (Fin n)) : Finset (Fin m) := I.restrictAgents Finset.univ G

/-- Agent `i`'s expected utility `u_i(α, S) = α_i · f(S) − c(S_i)` (p. 10), for any real share vector `α`. -/
def agentUtil (α : Fin n → ℝ) (S : Finset (Fin m)) (i : Fin n) : ℝ := α i * I.f S - I.cost (I.part S i)

/-- `S ∈ NE(α)`: the profile `S` is a pure Nash equilibrium under the share vector `α` (p. 10): for every agent
`i` and every `S'_i ⊆ T_i`, `α_i f(S_i ⊔ S_{−i}) − c(S_i) ≥ α_i f(S'_i ⊔ S_{−i}) − c(S'_i)`.

**Formalization Note** `α` is any real vector: the paper applies the notion to `2α` (Lemma 2.3) and `γ·α|A'`
(Lemma 2.6), which can leave `[0,1]^A`. Being a contract is the separate predicate `IsContract`. -/
def IsNE (α : Fin n → ℝ) (S : Finset (Fin m)) : Prop :=
  ∀ i : Fin n, ∀ D ⊆ I.actions i,
    α i * I.f (I.rest S i ∪ D) - I.cost D ≤ α i * I.f S - I.cost (I.part S i)

/-- **Subset stability** (Definition 2.2, p. 11): no agent strictly gains by switching to a subset of the
actions it takes. -/
def IsSubsetStable (α : Fin n → ℝ) (S : Finset (Fin m)) : Prop :=
  ∀ i : Fin n, ∀ D ⊆ I.part S i,
    α i * I.f (I.rest S i ∪ D) - I.cost D ≤ α i * I.f S - I.cost (I.part S i)

/-- **Dropout stability** (Definition 2.5, p. 11): every agent weakly prefers its actions to shirking,
`α_i f(S_i ∪ S_{−i}) − c(S_i) ≥ α_i f(S_{−i})`. -/
def IsDropoutStable (α : Fin n → ℝ) (S : Finset (Fin m)) : Prop :=
  ∀ i : Fin n, α i * I.f (I.rest S i) ≤ α i * I.f S - I.cost (I.part S i)

/-- The principal's utility (profit) `u_P(α, S) = (1 − Σ_i α_i) f(S)` (p. 10). -/
def principalUtil (α : Fin n → ℝ) (S : Finset (Fin m)) : ℝ := (1 - ∑ i, α i) * I.f S

/-- **Standing assumptions without the unit bound** (pp. 9–10): costs `c_j ≥ 0`, `f` monotone and `f(∅) = 0`.
Lemma-level statements about the unscaled hard instances (values above 1) use this predicate. -/
def IsStandard : Prop := (∀ j, 0 ≤ I.c j) ∧ Monotone I.f ∧ I.f ∅ = 0

/-- **All standing assumptions** (pp. 9–10): `IsStandard` and `f : 2^T → [0, 1]`. -/
def IsValid : Prop := I.IsStandard ∧ ∀ S, I.f S ≤ 1

/-- **Binary actions** (p. 9): every agent has exactly one action, `|T_i| = 1`. -/
def IsBinaryAction : Prop := ∀ i : Fin n, (I.actions i).card = 1

end Instance

/-- `α` is a **contract**: `α ∈ [0,1]^A` (p. 9). -/
def IsContract (α : Fin n → ℝ) : Prop := ∀ i, 0 ≤ α i ∧ α i ≤ 1

/-- An **Appendix B contract**: a contract that is individually rational for the principal,
`Σ_i α_i ≤ 1` (p. 33: "we implicitly assume the restriction of all contracts to … Σ α_i ≤ 1"). -/
def IsIRContract (α : Fin n → ℝ) : Prop := IsContract α ∧ ∑ i, α i ≤ 1

/-- **Equal-pay** (Definition 2.1, p. 10): `α_i = α_j` for any two agents with non-zero payments. -/
def IsEqualPay (α : Fin n → ℝ) : Prop := ∀ i j, α i ≠ 0 → α j ≠ 0 → α i = α j

/-- **γ-equal-pay** (Definition A.1, p. 31): for any two non-zero payments `α_i ≥ α_j`, `α_i/α_j ≤ γ`.

**Formalization Note** Written `α_i ≤ γ·α_j`; for a contract a non-zero payment is positive, so this is the
printed ratio condition. -/
def IsGammaEqualPay (γ : ℝ) (α : Fin n → ℝ) : Prop :=
  ∀ i j, α i ≠ 0 → α j ≠ 0 → α j ≤ α i → α i ≤ γ * α j

/-- A **single-agent contract**: at most one agent receives a non-zero payment (Appendix C, p. 38). -/
def IsSingleAgent (α : Fin n → ℝ) : Prop := ∀ i j, α i ≠ 0 → α j ≠ 0 → i = j

/-- `α^eq(t, G)`: pays `t` to every agent of `G` and zero to all others (p. 10). -/
def alphaEq (t : ℝ) (G : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ G then t else 0

/-- `α|G = α · 1[i ∈ G]`, the projection of `α` onto `G` (p. 10). -/
def restrictContract (α : Fin n → ℝ) (G : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ G then α i else 0

namespace Instance

variable (I : Instance n m)

/-- The value of `α` at its **best equilibrium**: `sup_{S ∈ NE(α)} u_P(α, S)` (Definition 5.1, p. 22).

**Formalization Note** `NE(α)` is finite and, for every contract, non-empty ([DEFK25b], p. 10), so this real
supremum is a maximum. -/
noncomputable def bestValue (α : Fin n → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ S, I.IsNE α S ∧ v = I.principalUtil α S}

/-- The value of an algorithm's output: its best-equilibrium value if it is a contract, and `0` otherwise
(a non-contract is not an admissible output). -/
noncomputable def outValue (α : Fin n → ℝ) : ℝ := by
  classical exact if IsContract α then I.bestValue α else 0

/-- `OPT_unc`: the best principal utility over all contracts and their equilibria (Definition 5.1, p. 22).

**Formalization Note** The set contains `u_P(0, ∅) = 0` (the zero contract induces `∅`) and is bounded above by
`max_S f(S)` when `f ≥ 0`, so the real `sSup` is the paper's maximum. -/
noncomputable def OPTunc : ℝ :=
  sSup {v : ℝ | ∃ α S, IsContract α ∧ I.IsNE α S ∧ v = I.principalUtil α S}

/-- `OPT_eq`: the best principal utility over equal-pay contracts and their equilibria (Definition 5.1). -/
noncomputable def OPTeq : ℝ :=
  sSup {v : ℝ | ∃ α S, IsContract α ∧ IsEqualPay α ∧ I.IsNE α S ∧ v = I.principalUtil α S}

/-- `OPT_γ-eq`: the best principal utility over γ-equal-pay contracts and their equilibria (Observation 4.1). -/
noncomputable def OPTgammaEq (γ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ α S, IsContract α ∧ IsGammaEqualPay γ α ∧ I.IsNE α S ∧ v = I.principalUtil α S}

/-- The **demand set** `D_f(p) = argmax_{S ⊆ T} {f(S) − Σ_{j ∈ S} p_j}` (p. 11). -/
noncomputable def demandSet (p : Fin m → ℝ) : Finset (Finset (Fin m)) := by
  classical exact Finset.univ.filter fun S => ∀ X, I.f X - ∑ j ∈ X, p j ≤ I.f S - ∑ j ∈ S, p j

end Instance

/-- `S` is a demand bundle of `f` at prices `p` (p. 11). -/
def IsDemand (f : Finset (Fin m) → ℝ) (p : Fin m → ℝ) (S : Finset (Fin m)) : Prop :=
  ∀ X, f X - ∑ j ∈ X, p j ≤ f S - ∑ j ∈ S, p j

end EqualPay


