-- Prove2me | Definitions.hex_8d.hex_aa.Def_P06_CyclicResidualPadding
-- name    : P06_CyclicResidualPadding
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T10:33:32.455194+00:00
-- url     : https://prove2.me/theorems/8daad2d9-7b06-59fb-8749-37031763397e
-- title:
--   Cyclic residual slots and fresh-clause buckets
-- statement:
--   Finite cyclic degree-four stream counts, the induced residual profile, contiguous old-stub blocks, deterministic block-owner selection, and the indexed all-fresh bucket family.
-- source:
--   P06 research archive, cyclic residual all-fresh completion component; no originality claim.

def cyclicMixedStream (F H : Nat) : List Nat :=
  (List.range (H / F)).flatMap (fun _ => List.range F) ++ List.range (H % F)

def cyclicResidualCounts (F H : Nat) : List Nat :=
  (List.range F).map (fun v => 4 - (cyclicMixedStream F H).count v)

def bucketPositions (L b : Nat) : List Nat := [b, b + L, b + 2 * L]

structure OldStubBlock where
  varId : Nat
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

def oldStubBlocksFrom : List Nat → Nat → Nat → List OldStubBlock
  | [], _, _ => []
  | deficit :: deficits, start, varId =>
      ⟨varId, start, deficit⟩ :: oldStubBlocksFrom deficits (start + deficit) (varId + 1)

def oldStubBlocks (deficits : List Nat) : List OldStubBlock :=
  oldStubBlocksFrom deficits 0 0

def stubsOfBlock (b : OldStubBlock) : List (Nat × Nat) :=
  (List.range b.size).map (fun k => (b.varId, b.start + k))

def oldStubsByBlock (deficits : List Nat) : List (Nat × Nat) :=
  (oldStubBlocks deficits).flatMap stubsOfBlock

noncomputable def oldStubOwner (deficits : List Nat) (p : Nat) : Nat :=
  (((oldStubBlocks deficits).find? (fun b =>
      decide (b.start ≤ p ∧ p < b.start + b.size))).getD ⟨0, 0, 0⟩).varId

noncomputable def residualFreshOnlyClauseFamily
    (F H L : Nat) : List (List (Sum Nat Nat)) :=
  (List.range L).map (fun b =>
    [ Sum.inr (oldStubOwner (cyclicResidualCounts F H) b),
      Sum.inr (oldStubOwner (cyclicResidualCounts F H) (b + L)),
      Sum.inr (oldStubOwner (cyclicResidualCounts F H) (b + 2 * L)) ])

/-- For `F ≥ 3`, `L ≥ 1`, and `H + 3L = 4F`, residual slots split into `L`
all-fresh clauses of length three, with no repeated variable within a clause. -/
def residualPaddingStatement : Prop :=
  ∀ (F H L : Nat), 3 ≤ F → 1 ≤ L → H + 3 * L = 4 * F →
    (cyclicResidualCounts F H).sum = 3 * L ∧
    (∀ v, v < F → 4 - (cyclicMixedStream F H).count v ≤ L) ∧
    (residualFreshOnlyClauseFamily F H L).length = L ∧
    (∀ clause, clause ∈ residualFreshOnlyClauseFamily F H L →
      clause.length = 3 ∧ clause.Nodup)


