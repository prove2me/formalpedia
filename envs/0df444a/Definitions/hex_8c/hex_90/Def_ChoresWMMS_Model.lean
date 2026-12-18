-- Prove2me | Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
-- name    : ChoresWMMS_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:46.132391+00:00
-- url     : https://prove2.me/theorems/8c9097c7-14b0-5099-b81b-1f2b729b990c
-- title:
--   Chore-allocation instances, allocations, weighted maximin share and α-WMMS
-- statement:
--   An instance has a nonempty finite set $N$ of agents with weights $w_i$ and a finite set $M$ of indivisible chores with additive costs $v_i(S)=\sum_{e\in S}v_i(e)$; it is *valid* (the paper's model) when every $w_i>0$ and every $v_i(e)\ge 0$ (zero costs allowed). *Normalized* means $\sum_i w_i=1$. An allocation is a complete assignment $A:M\to N$ (an $n$-partition, empty bundles allowed). The weighted maximin share is $\mathrm{WMMS}_i = w_i\cdot\min_{A}\max_j v_i(A_j)/w_j$, the minimum over all allocations. A partition is WMMS-defining for $i$ if $v_i(A_j)/w_j\le \mathrm{WMMS}_i/w_i$ for all $j$. $A$ is $\alpha$-WMMS (Definition 1) if $v_i(A_i)\le\alpha\,\mathrm{WMMS}_i$ for all $i$, and *no allocation is better than $\rho$-WMMS* if no allocation is $\beta$-WMMS for any $\beta<\rho$.
-- source:
--   Bo Li, Fangxiao Wang and Shiji Xing, Constant Weighted Maximin Share Approximations for Chores, arXiv:2510.06581v2, Section 2 and Definition 1, pp. 5-6

import Mathlib

/-!
# Weighted maximin share (WMMS) for chores: instances, allocations, WMMS, α-WMMS

Bo Li, Fangxiao Wang and Shiji Xing, *Constant Weighted Maximin Share Approximations for
Chores*, arXiv:2510.06581v2, Section 2 (pp. 5–6; printed page = PDF page).

* Agents form a finite nonempty type `N`, items a finite type `M` (the paper's
  `N = {a_1,…,a_n}` and `M = {e_1,…,e_m}`).
* An instance carries weights `w : N → ℝ` and additive costs `v : N → M → ℝ`; `Instance.Valid`
  is the paper's model: every weight is positive and every item cost is nonnegative (zero costs
  allowed). Normalized weights `∑ w = 1` are a separate predicate, used only where the paper's
  object needs them (the WMMS notion does not, p. 5).
* An allocation is a complete assignment `A : M → N` of every item to an agent (an `n`-partition
  of `M`; empty bundles allowed).
* `WMMS I i = w_i · min_{A} max_j v_i(A_j)/w_j`, the minimum over the finite nonempty set of all
  allocations (a `Finset.inf'`, no junk value).
-/

noncomputable section

namespace ChoresWMMS

open Finset

/-- A chore-allocation instance `(N, M, w, v)`: weight `w i` of agent `i` and cost `v i e` of
item `e` for agent `i`; the cost of a bundle is additive (`Instance.cost`). -/
structure Instance (N M : Type) where
  /-- The weight `w_i` of agent `i`. -/
  w : N → ℝ
  /-- The cost `v_i(e)` of item `e` for agent `i`. -/
  v : N → M → ℝ

namespace Instance

variable {N M : Type}

/-- The paper's model (p. 5): positive weights and nonnegative item costs. -/
def Valid (I : Instance N M) : Prop :=
  (∀ i, 0 < I.w i) ∧ ∀ i e, 0 ≤ I.v i e

/-- Normalized weights `w_1 + ⋯ + w_n = 1` (p. 5). -/
def Normalized [Fintype N] (I : Instance N M) : Prop :=
  ∑ i, I.w i = 1

/-- Additive cost `v_i(S) = ∑_{e ∈ S} v_i(e)` of a bundle `S`. -/
def cost (I : Instance N M) (i : N) (S : Finset M) : ℝ :=
  ∑ e ∈ S, I.v i e

end Instance

/-- The bundle `A_j = {e | A e = j}` of agent `j` under the allocation `A : M → N`. -/
def bundle {N M : Type} [Fintype M] [DecidableEq N] (A : M → N) (j : N) : Finset M :=
  univ.filter fun e => A e = j

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

/-- The unfairness ratio of allocation `A` from agent `i`'s point of view:
`max_{j} v_i(A_j) / w_j` (p. 5). -/
def unfairness (I : Instance N M) (i : N) (A : M → N) : ℝ :=
  univ.sup' univ_nonempty fun j => I.cost i (bundle A j) / I.w j

/-- The weighted maximin share `WMMS_i = w_i · min_{A ∈ 𝒜} max_{j} v_i(A_j)/w_j` (p. 5), the
minimum over all (complete) allocations. -/
def WMMS (I : Instance N M) (i : N) : ℝ :=
  I.w i * (univ : Finset (M → N)).inf' univ_nonempty fun A => unfairness I i A

/-- `A` is a WMMS-defining partition for agent `i` (p. 5):
`v_i(A_j)/w_j ≤ WMMS_i/w_i` for every agent `j`. -/
def IsWMMSDefining (I : Instance N M) (i : N) (A : M → N) : Prop :=
  ∀ j, I.cost i (bundle A j) / I.w j ≤ WMMS I i / I.w i

/-- Definition 1 (p. 6): `A` is `α`-approximate WMMS fair (`α`-WMMS) if
`v_i(A_i) ≤ α · WMMS_i` for every agent `i`; `1`-WMMS is WMMS-fair. (Definition 1 takes
`α ≥ 1`; each theorem states its range of `α`.) -/
def IsApproxWMMS (I : Instance N M) (α : ℝ) (A : M → N) : Prop :=
  ∀ i, I.cost i (bundle A i) ≤ α * WMMS I i

/-- "No allocation is better than `ρ`-WMMS": no allocation is `β`-WMMS for any `β < ρ`. -/
def NoAllocationBetterThan (I : Instance N M) (ρ : ℝ) : Prop :=
  ∀ A : M → N, ∀ β : ℝ, β < ρ → ¬ IsApproxWMMS I β A

end ChoresWMMS


