-- Prove2me | Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T08:11:27.50201+00:00
-- url     : https://prove2.me/theorems/d464bbf8-4ec6-5cd9-8693-05a8d8a9b851
-- title:
--   Two-pass normalization of a decomposition edit frame
-- statement:
--   Track last removals, the remaining record count, and the edits to surviving pieces.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

private def isRemoval (key : ℕ) : PieceEdit → Bool
  | .remove other => other == key
  | _ => false

private def wasRemoved (edits : List PieceEdit) (key : ℕ) : Bool :=
  edits.any (isRemoval key)

/-- The first pass retires the old pieces whose keys are removed at any
point in this frame. The replay keeps only edits to surviving lifetimes.
`wasRemoved` specifies the query that the implementation answers from
its table of last removal positions. -/
def survivingFrameEdits : List PieceEdit → List PieceEdit
  | [] => []
  | edit :: rest =>
    match edit with
    | .remove _ => survivingFrameEdits rest
    | .eraseEdge key _ | .create key _ _ =>
      if wasRemoved rest key then survivingFrameEdits rest else edit :: survivingFrameEdits rest

def survivingOldBatches (edits : List PieceEdit) (batches : List PieceBatch) : List PieceBatch :=
  batches.filter fun batch => !wasRemoved edits batch.start.key

def frameRemovalEdits (edits : List PieceEdit) : List PieceEdit :=
  edits.filter (fun edit => match edit with | .remove _ => true | _ => false)

def frameRecordCount (edits : List PieceEdit) : ℕ := (edits.map pieceEditRecords).sum

/-- A positive mark is the number of raw records remaining at the last
removal of a key, counting the removal record itself. -/
def lastRemovalRank (key : ℕ) : List PieceEdit → ℕ
  | [] => 0
  | edit :: rest =>
    let later := lastRemovalRank key rest
    if later = 0 ∧ isRemoval key edit then frameRecordCount (edit :: rest) else later

def scanRemovalRanks : List PieceEdit → (ℕ → ℕ) → (ℕ → ℕ)
  | [] => id
  | edit :: rest => fun table =>
    scanRemovalRanks rest (match edit with
      | .remove key => Function.update table key (frameRecordCount (edit :: rest))
      | _ => table)

structure FrameScanState where
  remaining : ℕ
  ranks : ℕ → ℕ
  batches : List PieceBatch

/-- The ghost state of the first pass matches the remaining-record
register, the mark table, and the old directory entries it can retire. -/
def advanceFrameScan (scan : FrameScanState) (edit : PieceEdit) : FrameScanState :=
  let remaining := scan.remaining-pieceEditRecords edit
  match edit with
  | .remove key =>
    ⟨remaining,Function.update scan.ranks key scan.remaining,advancePieceBatches scan.batches edit⟩
  | _ => {scan with remaining := remaining}

/-- Replay updates a surviving batch and clears a mark only at its last
removal. The same accumulator records the cursor count and table. -/
def advanceFrameReplay (scan : FrameScanState) (edit : PieceEdit) : FrameScanState :=
  let remaining := scan.remaining-pieceEditRecords edit
  match edit with
  | .remove key =>
    let ranks := if scan.ranks key = scan.remaining then Function.update scan.ranks key 0 else scan.ranks
    ⟨remaining,ranks,scan.batches⟩
  | .eraseEdge key _ | .create key _ _ =>
    let batches := if scan.ranks key = 0 then advancePieceBatches scan.batches edit else scan.batches
    ⟨remaining,scan.ranks,batches⟩

end AdaptiveRefresh.Main.Reduction


