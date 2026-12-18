-- Prove2me | Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
-- name    : BlackBoxContracts_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:12.591035+00:00
-- url     : https://prove2.me/theorems/8fde08b6-f673-5d7a-b19c-9c01b9e4d749
-- title:
--   Multi-agent combinatorial contracts: instances, utilities, PNE, MNE, CE, CCE and dropout stability (§2, Definitions 2.1–2.4, 2.6)
-- statement:
--   Section 2 of the paper. Agents $\iota$ and actions $T$; each action $j$ has an owner, and agent $i$'s actions are $A_i$ (pairwise disjoint, covering $T$). A reward $f: 2^T\to\mathbb R$ and, for each agent, a cost function on subsets of $A_i$; `Model.additive` is the paper's additive model $c(S_i)=\sum_{j\in S_i}c_j$ (Remark 3.2 uses general per-agent cost functions). For a set of actions $S$: $S_i=S\cap A_i$, $S_{-i}=\bigcup_{i'\ne i}S_{i'}$, $u_i(S,\alpha)=\alpha_i f(S)-c(S_i)$, $u_P(S,\alpha)=(1-\sum_i\alpha_i)f(S)$, and $u_P(D,\alpha)=\mathbb E_{S\sim D}[u_P(S,\alpha)]$ for a distribution $D$ over sets of actions. A contract is $\alpha\in[0,1]^n$ (`IsContract`); the equilibrium notions accept any real share vector.
--
--   * PNE (Def. 2.1): for all $i$ and $T_i\subseteq A_i$, $\alpha_i f(S_{-i}\cup S_i)-c(S_i)\ge\alpha_i f(S_{-i}\cup T_i)-c(T_i)$.
--   * CCE (Def. 2.4): the same inequality in expectation over $S\sim D$, for every fixed $T_i\subseteq A_i$.
--   * CE (Def. 2.3): in expectation, against every map $\pi_i:2^{A_i}\to2^{A_i}$ applied to $S_i$.
--   * MNE (Def. 2.2): a CCE that is a product distribution: $D(S)=\prod_i D_i(S_i)$ for distributions $D_i$ over subsets of $A_i$.
--   * Dropout stability (Def. 2.6): $\mathbb E[\alpha_i f(S)-c(S_i)]\ge\mathbb E[\alpha_i f(S_{-i})]$ for every $i$.
-- source:
--   arXiv:2511.19358v1, Section 2 (Definitions 2.1–2.4, 2.6), pp. 9–11

import Mathlib

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Multi-agent combinatorial contracts** (Dütting, Ezra, Feldman, Kesselheim, *Black-Box Lifting and
Robustness Theorems for Multi-Agent Contracts*, arXiv:2511.19358v1, §2 "Preliminaries", pp. 9–11).

Agents `ι`, actions `T`; `owner j` is the agent owning action `j`, so the action sets
`A_i = owner⁻¹(i)` are pairwise disjoint and cover `T`. `f` is the reward of a set of actions and
`cost i X` is agent `i`'s cost for a set `X ⊆ A_i`. The paper's costs are additive,
`c(S_i) = ∑_{j ∈ S_i} c_j` (`Model.additive`); Remark 3.2 allows an arbitrary normalized non-negative
cost function `c_i : 2^{A_i} → ℝ_{≥0}` per agent, which is why the model carries one cost function
per agent. The model is only ever evaluated at `cost i X` with `X ⊆ A_i`. -/
structure Model (ι T : Type*) where
  /-- The agent owning each action. -/
  owner : T → ι
  /-- The reward function `f : 2^A → ℝ`. -/
  f : Finset T → ℝ
  /-- Agent `i`'s cost of a set of its own actions. -/
  cost : ι → Finset T → ℝ

/-- A (linear) contract `α ∈ [0,1]^n` (p. 9). The equilibrium notions below accept any real share
vector `α : ι → ℝ`; being a contract is a separate condition. -/
def IsContract {ι : Type*} (α : ι → ℝ) : Prop := ∀ i, 0 ≤ α i ∧ α i ≤ 1

/-- The expectation `E_{S∼D}[g(S)] = ∑_S D(S) g(S)` of `g` under a distribution `D` over sets of
actions. -/
noncomputable def expect {T : Type*} [Fintype T] [DecidableEq T] (D : PMF (Finset T))
    (g : Finset T → ℝ) : ℝ :=
  ∑ S, (D S).toReal * g S

namespace Model

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

/-- The model with additive costs `c(X) = ∑_{j ∈ X} c_j` (§2, p. 9). -/
def additive (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) : Model ι T where
  owner := owner
  f := f
  cost := fun _ X => ∑ j ∈ X, c j

variable (M : Model ι T)

/-- `A_i`, the actions of agent `i`. -/
def actions (i : ι) : Finset T := Finset.univ.filter (fun j => M.owner j = i)

/-- `S_i = S ∩ A_i`. -/
def own (S : Finset T) (i : ι) : Finset T := S.filter (fun j => M.owner j = i)

/-- `S_{-i} = ⋃_{i' ≠ i} S_{i'}`. -/
def others (S : Finset T) (i : ι) : Finset T := S.filter (fun j => M.owner j ≠ i)

/-- `⋃_{i ∈ N'} S_i`, the actions of `S` taken by agents in `N'`. -/
def ownBy (S : Finset T) (N : Finset ι) : Finset T := S.filter (fun j => M.owner j ∈ N)

/-- Agent `i`'s utility `u_i(S, α) = α_i f(S) − c(S_i)`. -/
def agentUtil (α : ι → ℝ) (S : Finset T) (i : ι) : ℝ := α i * M.f S - M.cost i (M.own S i)

/-- The principal's utility `u_P(S, α) = (1 − ∑_i α_i) f(S)`. -/
def principalUtil (α : ι → ℝ) (S : Finset T) : ℝ := (1 - ∑ i, α i) * M.f S

/-- The principal's expected utility `u_P(D, α) = E_{S∼D}[u_P(S, α)]` (p. 10). -/
noncomputable def principalUtilD (α : ι → ℝ) (D : PMF (Finset T)) : ℝ :=
  expect D (fun S => M.principalUtil α S)

/-- **Definition 2.1 (Pure Nash Equilibrium).** `S ⊆ A` such that for every agent `i` and every
`T_i ⊆ A_i`, `α_i f(S_{-i} ∪ S_i) − c(S_i) ≥ α_i f(S_{-i} ∪ T_i) − c(T_i)`. -/
def IsPNE (α : ι → ℝ) (S : Finset T) : Prop :=
  ∀ i, ∀ X ⊆ M.actions i,
    α i * M.f (M.others S i ∪ X) - M.cost i X ≤
      α i * M.f (M.others S i ∪ M.own S i) - M.cost i (M.own S i)

/-- **Definition 2.4 (Coarse-Correlated Equilibrium).** A distribution `D` over sets of actions such
that for every agent `i` and every `T_i ⊆ A_i`,
`E_{S∼D}[α_i f(S_{-i} ∪ S_i) − c(S_i)] ≥ E_{S∼D}[α_i f(S_{-i} ∪ T_i) − c(T_i)]`. -/
def IsCCE (α : ι → ℝ) (D : PMF (Finset T)) : Prop :=
  ∀ i, ∀ X ⊆ M.actions i,
    expect D (fun S => α i * M.f (M.others S i ∪ X) - M.cost i X) ≤
      expect D (fun S => α i * M.f (M.others S i ∪ M.own S i) - M.cost i (M.own S i))

/-- **Definition 2.3 (Correlated Equilibrium).** A distribution `D` such that for every agent `i` and
every mapping `π_i : 2^{A_i} → 2^{A_i}`,
`E_{S∼D}[α_i f(S_{-i} ∪ S_i) − c(S_i)] ≥ E_{S∼D}[α_i f(S_{-i} ∪ π_i(S_i)) − c(π_i(S_i))]`.
A mapping is a function on `Finset T` sending subsets of `A_i` to subsets of `A_i` (its values on
other sets are never used). -/
def IsCE (α : ι → ℝ) (D : PMF (Finset T)) : Prop :=
  ∀ i, ∀ π : Finset T → Finset T, (∀ X ⊆ M.actions i, π X ⊆ M.actions i) →
    expect D (fun S => α i * M.f (M.others S i ∪ π (M.own S i)) - M.cost i (π (M.own S i))) ≤
      expect D (fun S => α i * M.f (M.others S i ∪ M.own S i) - M.cost i (M.own S i))

/-- `D = ∏_i D_i` is a product distribution: there are distributions `D_i` over subsets of `A_i` such
that `D` is the law of `⋃_i S_i` for independent `S_i ∼ D_i`, i.e. `D(S) = ∏_i D_i(S_i)`. -/
def IsProductDist (D : PMF (Finset T)) : Prop :=
  ∃ Ds : ι → PMF (Finset T), (∀ i X, Ds i X ≠ 0 → X ⊆ M.actions i) ∧
    ∀ S, D S = ∏ i, Ds i (M.own S i)

/-- **Definition 2.2 (Mixed Nash Equilibrium).** A product distribution `D = ∏_i D_i` satisfying the
inequality of Definition 2.4 for every agent `i` and every `T_i ⊆ A_i`. -/
def IsMNE (α : ι → ℝ) (D : PMF (Finset T)) : Prop := M.IsProductDist D ∧ M.IsCCE α D

/-- **Definition 2.6 (Dropout Stability).** For every agent `i`,
`E_{S∼D}[α_i f(S) − c(S_i)] ≥ E_{S∼D}[α_i f(S_{-i})]`. -/
def IsDropoutStable (α : ι → ℝ) (D : PMF (Finset T)) : Prop :=
  ∀ i, expect D (fun S => α i * M.f (M.others S i)) ≤
    expect D (fun S => α i * M.f S - M.cost i (M.own S i))

end Model

end BlackBoxContracts


