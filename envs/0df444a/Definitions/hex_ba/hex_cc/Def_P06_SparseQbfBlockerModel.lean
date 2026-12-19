-- Prove2me | Definitions.hex_ba.hex_cc.Def_P06_SparseQbfBlockerModel
-- name    : P06_SparseQbfBlockerModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:41:58.833647+00:00
-- url     : https://prove2.me/theorems/bacc5647-b36d-50d4-846f-887c2b88765b
-- title:
--   First-occurrence label compression for finite quantified CNFs and normalized blocker tables
-- statement:
--   Defines the clause-major label list, first-occurrence renaming into separate existential and universal blocks, the relabeled CNF, the finite existential-universal falsity predicate and the conflict blocker on its normalized query table.
-- source:
--   First-occurrence compression and assignment transport, composed with the first equivalence of the public P06_EncodedQbfBlockerResult.

import Definitions.hex_fd.hex_83.Def_P06_EncodedQbfBlockerModel

open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG
namespace SparseBlocker

def labels (c : CNF) := c.flatten.map Prod.fst
def X (c : CNF) := (labels c).length + 1
def W (c : CNF) := X c + (labels c).length

def rename (c : CNF) (x a : Nat) :=
  if a < x then (labels c).idxOf a else X c + (labels c).idxOf a

def relabel (r : Nat → Nat) (c : CNF) : CNF :=
  c.map (List.map (fun l => (r l.1, l.2)))

def compact (c : CNF) (x : Nat) := relabel (rename c x) c

def Q (c : CNF) (w x : Nat) (h : x ≤ w) : Prop :=
  ∃ e : Fin x → Bool, ∀ u : Fin (w - x) → Bool,
    cnfSatisfied (mergeFiniteAssignments w x h e u) c = false

def Blocks (c : CNF) (x : Nat) : Prop :=
  let d := compact c x
  let hw : 0 < W c := by unfold W X; omega
  let hx : 0 < X c := Nat.succ_pos _
  ∃ selected : Finset Nat, selected.card ≤ W c + X c ∧
    ∀ t, TableRun d (W c) (X c) hw hx (normalizedRows d (W c) (X c) hw hx)
        (encode d (W c) (X c) (.selectW ⟨0,hw⟩)) t (encode d (W c) (X c) .poison) →
      ∃ v ∈ selected, Conflict t v

def Statement (c : CNF) (w x : Nat) (hxw : x ≤ w) : Prop :=
  W c = 2 * c.flatten.length + 1 ∧ X c = c.flatten.length + 1 ∧
  (∀ i ∈ labels c, (labels c)[(labels c).idxOf i]? = some i ∧
    (rename c x i < X c ↔ i < x)) ∧
  (∀ i ∈ labels c, ∀ j ∈ labels c, rename c x i = rename c x j → i = j) ∧
  (∀ d ∈ compact c x, ∀ l ∈ d, l.1 < W c) ∧
  (Q c w x hxw ↔ Q (compact c x) (W c) (X c) (Nat.le_add_right _ _)) ∧
  (Blocks c x ↔ Q c w x hxw)

end SparseBlocker


