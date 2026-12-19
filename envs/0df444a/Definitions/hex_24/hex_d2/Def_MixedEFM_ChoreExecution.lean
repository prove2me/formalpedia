-- Prove2me | Definitions.hex_24.hex_d2.Def_MixedEFM_ChoreExecution
-- name    : MixedEFM_ChoreExecution
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:27:28.607266+00:00
-- url     : https://prove2.me/theorems/24d244df-571c-5677-b194-249877ff2d19
-- title:
--   Algorithm 1 — iterative perfect matching for objective chores
-- statement:
--   An execution pads objective chores with distinct zero-valued dummies to a multiple of the number of agents, repeatedly chooses a maximum-weight perfect matching on the remaining objects, removes the matched objects, discards dummies, and records the resulting complete item allocation.
-- source:
--   arXiv:2511.04891v2, Algorithm 1, p. 9

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

noncomputable section

namespace MixedEFM

/-- Algorithm 1 represented by all of its round choices.  `none` is a zero-valued dummy item;
the real items occur exactly once, and every round is maximum weight among assignments using
the then-available real and dummy items. -/
structure ChoreExecution {Agent Item : Type} [Fintype Agent] [DecidableEq Agent]
    [Fintype Item] [DecidableEq Item] (I : Model Agent Item) (A : Allocation Agent Item) where
  roundsCount : ℕ
  dummyCount : ℕ
  rounds : Fin roundsCount → Agent → Option Item
  padded_count : Fintype.card Item + dummyCount = roundsCount * Fintype.card Agent
  real_once : ∀ g : Item, ∃! ti : Fin roundsCount × Agent, rounds ti.1 ti.2 = some g
  dummy_total : ∑ t, (Finset.univ.filter fun i => rounds t i = none).card = dummyCount
  injective_round : ∀ t i j g, rounds t i = some g → rounds t j = some g → i = j
  round_optimal : ∀ t : Fin roundsCount, ∀ alt : Agent → Option Item,
    (∀ i j g, alt i = some g → alt j = some g → i = j) →
    (∀ i g, alt i = some g → ∀ s : Fin roundsCount,
      (s : ℕ) < (t : ℕ) → ∀ j, rounds s j ≠ some g) →
    (Finset.univ.filter fun i => alt i = none).card ≤
      dummyCount - (∑ s : Fin roundsCount,
        if (s : ℕ) < (t : ℕ) then (Finset.univ.filter fun i => rounds s i = none).card else (0 : ℕ)) →
    (∑ i, (alt i).elim 0 (I.value i)) ≤ ∑ i, (rounds t i).elim 0 (I.value i)
  output_owner : ∀ g, ∀ t i, rounds t i = some g → A.owner g = i

end MixedEFM


