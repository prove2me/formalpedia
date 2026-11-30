-- Prove2me | Definitions.hex_c7.hex_18.Def_B66P0612
-- name    : B66P0612
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:23:01.336862+00:00
-- url     : https://prove2.me/theorems/c7181467-e6d6-5a8f-b186-3edbd9b0646c
-- title:
--   Finite laminar families and weighted cover budgets
-- statement:
--   A finite family of blocks is laminar if all intersecting blocks are comparable. Count selected incidences at each point and sum the selected real costs.
-- source:
--   Formalized research result, inventory entry P06-12.

import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Real.Basic

namespace LaminarOddCover

/-- A finite set-family is laminar when intersecting members are comparable by inclusion. -/
def Laminar {α : Type*} [DecidableEq α] (family : Finset (Finset α)) : Prop :=
  ∀ ⦃A B : Finset α⦄, A ∈ family → B ∈ family → A ∩ B ≠ ∅ → A ⊆ B ∨ B ⊆ A

/-- Every point of `universe` belongs to an odd number of selected blocks. -/
def IsOddCover {α : Type*} [DecidableEq α] (domain : Finset α) (selected : Finset (Finset α)) : Prop :=
  ∀ x ∈ domain, Odd ((selected.filter fun block => x ∈ block).card)

/-- Every point of `universe` belongs to exactly one selected block. -/
def IsPartitionCover {α : Type*} [DecidableEq α] (domain : Finset α) (selected : Finset (Finset α)) : Prop :=
  ∀ x ∈ domain, (selected.filter fun block => x ∈ block).card = 1

/-- The total cost of a finite collection of blocks, with duplicate blocks impossible. -/
noncomputable def totalCost {α : Type*} (cost : Finset α → ℝ) (selected : Finset (Finset α)) : ℝ :=
  ∑ block ∈ selected, cost block

end LaminarOddCover


