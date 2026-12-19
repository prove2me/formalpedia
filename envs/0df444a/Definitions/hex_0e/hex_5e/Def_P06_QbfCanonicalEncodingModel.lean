-- Prove2me | Definitions.hex_0e.hex_5e.Def_P06_QbfCanonicalEncodingModel
-- name    : P06_QbfCanonicalEncodingModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:16:31.690865+00:00
-- url     : https://prove2.me/theorems/0e5ee777-bd6b-5077-9fea-4d5d3e241c59
-- title:
--   Deterministic six-plane encoder for structured two-block quantified CNFs
-- statement:
--   Sort normalized query-table sources by decreasing rank using list merge sort, use their positions as indices, and scan the rows to compute each bit of the six-plane output. The encoder takes only a CNF and an existential cut. It requires neither a supplied graph nor a numbering witness.
-- source:
--   A deterministic refinement of P06_QbfSixPlaneBridge, using P06_SparseQbfBlockerResult and P06_DagBitstackVerifier. The normalization, rank and trace arguments for the fixed ordering are proved here from the published model definitions.

import Definitions.hex_20.hex_77.Def_P06_QbfSixPlaneModel

namespace SixPlane.Instance
variable (D : Instance)

def ordered : List D.Id := D.sources.mergeSort fun a b => decide (D.rank b ≤ D.rank a)

theorem ordered_length : D.ordered.length = D.table.length := by simp [ordered,sources]

theorem mem_ordered (a : D.Id) : a ∈ D.ordered ↔ a ∈ D.sources := List.mem_mergeSort

local instance sumEq {α β : Type} [DecidableEq α] [DecidableEq β] : DecidableEq (α ⊕ β)
  | .inl a, .inl b => decidable_of_iff (a = b) (by simp)
  | .inr a, .inr b => decidable_of_iff (a = b) (by simp)
  | .inl _, .inr _ | .inr _, .inl _ => isFalse (by intro h; cases h)

local instance codeEq : DecidableEq D.Id := by
  unfold Id QueryDAG.ExplicitReductionDAG.Code
  infer_instance

local instance codeBEq : BEq D.Id := ⟨fun a b => decide (a = b)⟩

local instance codeLawful : LawfulBEq D.Id where
  rfl := by intro a; exact decide_eq_true (Eq.refl a)
  eq_of_beq := by intro a b h; exact of_decide_eq_true h

def position (a : D.Id) : D.Index :=
  ⟨D.ordered.idxOf a, by
    have h : D.ordered.idxOf a ≤ D.ordered.length := List.idxOf_le_length
    rw [D.ordered_length] at h
    unfold n
    omega⟩

def edgeBit (b : Bool) (i j : D.Index) := D.table.any fun r =>
  D.position r.source == i && r.label.isSome && D.position (D.dest r b) == j

def plane (k : Nat) (t : Nat) (i j : D.Index) : Bool :=
  match t with
  | 0 => i == D.position D.start
  | 1 => i == D.position D.sink
  | 2 => decide (i.val < k)
  | 3 => D.table.any fun r => D.position r.source == i && r.label == some j.val
  | 4 => D.edgeBit false i j
  | _ => D.edgeBit true i j

def emit (k : Nat) : List Bool := DAGBits.encode D.n (D.plane k)

end SixPlane.Instance

namespace SixPlane
open QueryDAG.FiniteGridChecker

def reduce (c : CNF) (x : Nat) : List Bool :=
  let D := sparse c x
  D.emit (D.w+D.x)

/-- The data transformation receives a CNF and a cut, not a chosen numbering or proof. -/
def CanonicalStatement : Prop :=
  ∀ (c : CNF) (w x : Nat) (hx : x ≤ w), (∀ i ∈ SparseBlocker.labels c, i < w) →
    let D := sparse c x
    let k := D.w + D.x
    D.Numbered D.position ∧ D.n ≤ nodeBound c ∧ k ≤ D.n ∧
      (∀ b, D.emit b = D.word D.position b) ∧
      (∀ b ≤ D.n, D.Transport D.position b) ∧
      (reduce c x).length = D.n + 1 + D.n*(6*D.n) ∧
      (reduce c x).length ≤ bitBound c ∧
      (DAGBits.language (reduce c x) ↔ SparseBlocker.Q c w x hx) ∧
      DAGBits.WordContract (reduce c x)

end SixPlane


