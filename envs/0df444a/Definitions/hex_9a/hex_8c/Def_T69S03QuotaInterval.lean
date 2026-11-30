-- Prove2me | Definitions.hex_9a.hex_8c.Def_T69S03QuotaInterval
-- name    : T69S03QuotaInterval
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:09:26.857572+00:00
-- url     : https://prove2.me/theorems/9a8c1a9d-e425-538a-b8cf-da2821a24349
-- title:
--   Finite prerequisite DAGs, closed selections, and color quotas
-- statement:
--   Def.lean models finite DAGs by a strictly increasing natural-number rank on every prerequisite edge, defines prerequisite-closed selections and exact color quota slices, states the two-color no-gap property, and encodes the explicit six-vertex two-chain three-color counterexample. The rank condition certifies acyclicity and does not assume the interval conclusion.
-- source:
--   S03 candidate event S03:305; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

namespace DependencyQuotaInterval

/-- A finite prerequisite digraph equipped with a strictly increasing rank.
The rank condition certifies that the directed prerequisite relation is acyclic. -/
structure FiniteDependencyDAG (V : Type*) [Fintype V] [DecidableEq V] where
  prerequisite : V → V → Prop
  rank : V → ℕ
  rank_lt : ∀ u v, prerequisite u v → rank u < rank v

def IsPrerequisiteClosed {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteDependencyDAG V) (S : Finset V) : Prop :=
  ∀ u v, G.prerequisite u v → v ∈ S → u ∈ S

/-- A quota slice records the exact number of selected vertices of each color. -/
def QuotaSlice {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    (G : FiniteDependencyDAG V) (color : V → C) (quota : C → ℕ) : Prop :=
  ∃ S : Finset V, IsPrerequisiteClosed G S ∧
    ∀ c, (S.filter fun v => color v = c).card = quota c

def TwoColorQuotaSlice {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteDependencyDAG V) (isRed : V → Bool) (red blue : ℕ) : Prop :=
  ∃ S : Finset V, IsPrerequisiteClosed G S ∧
    (S.filter fun v => isRed v).card = red ∧
    (S.filter fun v => !(isRed v)).card = blue

/-- No integer between two attainable blue counts is missing at a fixed red quota. -/
def HasNoGaps {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteDependencyDAG V) (isRed : V → Bool) (redQuota : ℕ) : Prop :=
  ∀ b₁ b₂, TwoColorQuotaSlice G isRed redQuota b₁ →
    TwoColorQuotaSlice G isRed redQuota b₂ → b₁ ≤ b₂ →
      ∀ b, b₁ ≤ b → b ≤ b₂ → TwoColorQuotaSlice G isRed redQuota b

abbrev ChainVertex := Fin 6
abbrev ChainColor := Fin 3

def redA : ChainVertex := 0
def greenOne : ChainVertex := 1
def greenTwo : ChainVertex := 2
def blueA : ChainVertex := 3
def redB : ChainVertex := 4
def blueB : ChainVertex := 5

def chainPrerequisite (u v : ChainVertex) : Prop :=
  (u = redA ∧ v = greenOne) ∨
  (u = greenOne ∧ v = greenTwo) ∨
  (u = greenTwo ∧ v = blueA) ∨
  (u = redB ∧ v = blueB)

def threeColorExample : FiniteDependencyDAG ChainVertex where
  prerequisite := chainPrerequisite
  rank := fun v => v.val
  rank_lt := by
    intro u v huv
    simp [chainPrerequisite, redA, greenOne, greenTwo, blueA, redB, blueB] at huv
    rcases huv with h | h | h | h
    · rcases h with ⟨rfl, rfl⟩
      norm_num
    · rcases h with ⟨rfl, rfl⟩
      norm_num
    · rcases h with ⟨rfl, rfl⟩
      norm_num
    · rcases h with ⟨rfl, rfl⟩
      norm_num

def chainColor (v : ChainVertex) : ChainColor :=
  if v = redA ∨ v = redB then 0
  else if v = greenOne ∨ v = greenTwo then 1
  else 2

def threeColorQuota (greenCount : ℕ) (c : ChainColor) : ℕ :=
  if c = 0 then 1 else if c = 1 then greenCount else 1

def threeColorExampleFeasible (greenCount : ℕ) : Prop :=
  QuotaSlice threeColorExample chainColor (threeColorQuota greenCount)

end DependencyQuotaInterval


