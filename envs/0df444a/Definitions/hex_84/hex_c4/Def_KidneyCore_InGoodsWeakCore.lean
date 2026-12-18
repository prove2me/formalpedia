-- Prove2me | Definitions.hex_84.hex_c4.Def_KidneyCore_InGoodsWeakCore
-- name    : KidneyCore_InGoodsWeakCore
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:25:46.746175+00:00
-- url     : https://prove2.me/theorems/84c4bb16-0e9a-59af-badf-537690a22ffd
-- title:
--   Finite goods allocations and coalition endowment reallocation
-- statement:
--   A finite goods allocation assigns every good to one agent. A coalition reallocation assigns a good inside the coalition exactly when that good's original owner is in the coalition, so it repartitions precisely the coalition's endowment. The allocation is in the weak core when no nonempty coalition can strictly improve every member.
-- source:
--   arXiv:2602.10725v2, Definition 8

import Mathlib

namespace KidneyCore

/-- A goods allocation assigns every good to one agent. -/
abbrev GoodsAllocation (Agent Good : Type*) := Good → Agent

/-- The bundle assigned to an agent. -/
def allocatedBundle {Agent Good : Type*} [Fintype Good] [DecidableEq Agent]
    (x : GoodsAllocation Agent Good) (i : Agent) : Finset Good :=
  Finset.univ.filter fun g => x g = i

/-- A coalition reallocation partitions exactly the coalition's original endowment: a good is
assigned inside the coalition exactly when its original owner lies in the coalition. -/
def IsCoalitionReallocation {Agent Good : Type*} (owner : Good → Agent)
    (S : Set Agent) (x : GoodsAllocation Agent Good) : Prop :=
  ∀ g, x g ∈ S ↔ owner g ∈ S

/-- Weak-core allocation for indivisible goods: no nonempty coalition can repartition exactly its
endowment so as to strictly improve every member. -/
def InGoodsWeakCore {Agent Good : Type*} [Fintype Good] [DecidableEq Agent]
    (owner : Good → Agent) (value : Agent → Finset Good → ℕ)
    (x : GoodsAllocation Agent Good) : Prop :=
  ¬ ∃ S : Set Agent, S.Nonempty ∧ ∃ y : GoodsAllocation Agent Good,
    IsCoalitionReallocation owner S y ∧
      ∀ i ∈ S, value i (allocatedBundle x i) < value i (allocatedBundle y i)

end KidneyCore


