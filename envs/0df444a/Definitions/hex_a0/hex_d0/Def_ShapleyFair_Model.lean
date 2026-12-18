-- Prove2me | Definitions.hex_a0.hex_d0.Def_ShapleyFair_Model
-- name    : ShapleyFair_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:04:23.346402+00:00
-- url     : https://prove2.me/theorems/a0d02bd2-1f3f-578d-b18f-8f2f358ed139
-- title:
--   Divisible-goods instances, group welfare, Shapley value, and fairness notions
-- statement:
--   A finite instance has $n$ agents and $m$ divisible unit-supply items. Valuations are nonnegative on $[0,1]^m$ and vanish at zero. Feasibility means exact market clearing. The group welfare $f(S,y)$ is the supremum welfare from splitting exactly $y$ among $S$, with $f(\varnothing,y)=0$. The Shapley value is the uniform permutation average of marginal contributions. The bundle also defines $\alpha$-SVF without dividing by utility, the optimal ratio as an infimum, proportionality, envy-freeness, WPROP, and linearity.
-- source:
--   arXiv:2606.16743v1, Section 2 and Definitions 2.1-2.5 and 2.8, pp. 5-8

import Mathlib

noncomputable section

open scoped BigOperators

namespace ShapleyFair

/-- A divisible bundle of `m` unit-supply items. -/
abbrev Bundle (m : ℕ) := Fin m → ℝ

/-- A bundle for every one of `n` agents. -/
abbrev Allocation (n m : ℕ) := Fin n → Bundle m

/-- Membership in the coordinate cube `[0,1]^m`. -/
def InCube {m : ℕ} (x : Bundle m) : Prop :=
  ∀ e, 0 ≤ x e ∧ x e ≤ 1

/-- A valuation profile. The source's nonnegativity and zero-normalization assumptions are
recorded separately in `Instance.Valid`. -/
structure Instance (n m : ℕ) where
  value : Fin n → Bundle m → ℝ

namespace Instance

def Valid {n m : ℕ} (I : Instance n m) : Prop :=
  (∀ i x, InCube x → 0 ≤ I.value i x) ∧ ∀ i, I.value i 0 = 0

end Instance

/-- An allocation is a collection of bundles, without the market-clearing condition. -/
def IsAllocation {n m : ℕ} (x : Allocation n m) : Prop :=
  ∀ i, InCube (x i)

/-- Feasibility uses equality: every item is allocated in total amount exactly one. -/
def Feasible {n m : ℕ} (x : Allocation n m) : Prop :=
  IsAllocation x ∧ ∀ e, ∑ i, x i e = 1

def fullBundle (m : ℕ) : Bundle m := fun _ => 1

/-- Equation (1). The empty coalition is explicitly assigned value zero. For a nonempty
coalition the supremum is over splits of exactly `y`, not splits using at most `y`. -/
def groupWelfare {n m : ℕ} (I : Instance n m) (S : Finset (Fin n))
    (y : Bundle m) : ℝ :=
  if S = ∅ then 0 else
    sSup {w : ℝ | ∃ z : Allocation n m,
      (∀ i ∈ S, InCube (z i)) ∧
      (∀ i, i ∉ S → z i = 0) ∧
      (∀ e, ∑ i ∈ S, z i e = y e) ∧
      w = ∑ i ∈ S, I.value i (z i)}

def coalitionValue {n m : ℕ} (I : Instance n m) (S : Finset (Fin n)) : ℝ :=
  groupWelfare I S (fullBundle m)

/-- The source writes a maximum in (1). This predicate records exactly that the defining
supremum is attained whenever the coalition is nonempty and the resource vector is a bundle. -/
def HasGroupWelfareMaxima {n m : ℕ} (I : Instance n m) : Prop :=
  ∀ (S : Finset (Fin n)) (y : Bundle m), S.Nonempty → InCube y →
    ∃ z : Allocation n m,
      (∀ i ∈ S, InCube (z i)) ∧
      (∀ i, i ∉ S → z i = 0) ∧
      (∀ e, ∑ i ∈ S, z i e = y e) ∧
      groupWelfare I S y = ∑ i ∈ S, I.value i (z i)

/-- The agents before `i` in the arrival order `π`. -/
def predecessors {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => π j < π i

def marginalContribution {n m : ℕ} (I : Instance n m)
    (π : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  coalitionValue I (insert i (predecessors π i)) - coalitionValue I (predecessors π i)

/-- Definition 2.1, as a uniform average over all permutations. -/
def shapleyValue {n m : ℕ} (I : Instance n m) (i : Fin n) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), marginalContribution I π i) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

/-- Definition 2.2. Division is by the approximation factor, never by an allocated utility. -/
def IsSVF {n m : ℕ} (I : Instance n m) (α : ℝ) (x : Allocation n m) : Prop :=
  1 ≤ α ∧ ∀ i, shapleyValue I i / α ≤ I.value i (x i)

/-- Definition 2.3 encoded without the potentially undefined ratios `ϕ_i / v_i(x_i)`. -/
def optimalRatio {n m : ℕ} (I : Instance n m) : ℝ :=
  sInf {α : ℝ | ∃ x : Allocation n m, Feasible x ∧ IsSVF I α x}

def IsProportional {n m : ℕ} (I : Instance n m) (α : ℝ)
    (x : Allocation n m) : Prop :=
  1 ≤ α ∧ ∀ i, I.value i (x i) ≥ I.value i (fullBundle m) / (α * n)

def IsEnvyFree {n m : ℕ} (I : Instance n m) (α : ℝ)
    (x : Allocation n m) : Prop :=
  1 ≤ α ∧ ∀ i j, I.value i (x i) ≥ I.value i (x j) / α

def IsWPROP {n m : ℕ} (I : Instance n m) (w : Fin n → ℝ) (α : ℝ)
    (x : Allocation n m) : Prop :=
  (∀ i, 0 < w i) ∧ 1 ≤ α ∧
    ∀ i, I.value i (x i) ≥ w i * I.value i (fullBundle m) / (α * ∑ j, w j)

/-- Linear valuations on the cube, used for the equality clause of the randomization remark. -/
def IsLinear {n m : ℕ} (I : Instance n m) : Prop :=
  ∃ a : Fin n → Fin m → ℝ, (∀ i e, 0 ≤ a i e) ∧
    ∀ i x, InCube x → I.value i x = ∑ e, x e * a i e

/-- The single-item instance used in the sharpness part of Lemma 2.7. -/
def envyHardInstance (n : ℕ) (β : ℝ) : Instance n 1 where
  value i x := if i.1 = 0 then β * x 0 else x 0

end ShapleyFair


