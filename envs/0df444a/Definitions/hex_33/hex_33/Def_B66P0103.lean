-- Prove2me | Definitions.hex_33.hex_33.Def_B66P0103
-- name    : B66P0103
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:26:04.631133+00:00
-- url     : https://prove2.me/theorems/333325c7-4d94-595d-a1d9-5484f35f137d
-- title:
--   Prescribed circuits, exclusive representatives and a one-pass basis extension
-- statement:
--   Simultaneous realization means equality with the actual fundamental circuits of the output basis. The scan tests independence once for each element of B. Distance is the cardinality of the elements of the resulting basis outside the given basis.
-- source:
--   Formalized research result, inventory entry P01-03.

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Finset.Union

namespace B66P01_03

variable {α : Type*} [DecidableEq α] {k : ℕ}
def carrier (C : Fin k → Finset α) := Finset.univ.biUnion C
def exclusive (C : Fin k → Finset α) (i : Fin k) (e : α) := e∈C i ∧ ∀ j, e∈C j → i=j
def retained (C : Fin k → Finset α) (f : Fin k → α) := carrier C \ Finset.univ.image f
def realizes (M : Matroid α) (C : Fin k → Finset α) (J : Finset α) :=
  M.IsBase (↑J) ∧ ∀ i, ∃ e ∈ C i, e∉J ∧ (C i : Set α)=M.fundCircuit e (↑J)
def preferred (C : Fin k → Finset α) (B : Finset α) (f : Fin k → α) := ∀ i,
  exclusive C i (f i) ∧ ((∃ x, exclusive C i x ∧ x∉B) → f i∉B)
noncomputable def greedy (M : Matroid α) (S : Finset α) : List α → Finset α := by
  classical
  exact fun l => l.foldl (fun s x => if M.Indep (↑(insert x s) : Set α) then insert x s else s) S

end B66P01_03


