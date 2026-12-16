-- Prove2me | Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T11:12:50.047792+00:00
-- url     : https://prove2.me/theorems/6d89e18f-02f3-537c-9d17-d75768eb4e15
-- title:
--   The initial report book for live piece incarnations
-- statement:
--   Record each creation stamp, the live directory, and deletions scoped to each incarnation.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

namespace AdaptiveRefresh.Main.Reduction

structure InitialBirth where
  stamp : ℕ
  piece : ExpanderPiece

structure InitialReportBook where
  next : ℕ := 1
  directory : ℕ → Option ℕ := fun _ => none
  erased : ℕ → List ℕ := fun _ => []
  births : List InitialBirth := []

def InitialReportBook.step (s : InitialReportBook) : PieceEdit → InitialReportBook
  | .create key parents edges =>
    {s with
      next := s.next+1
      directory := Function.update s.directory key (some s.next)
      births := ⟨s.next,newPiece key parents edges⟩ :: s.births}
  | .remove key => {s with directory := Function.update s.directory key none}
  | .eraseEdge key id =>
    match s.directory key with
    | none => s
    | some stamp => {s with erased := Function.update s.erased stamp (id::s.erased stamp)}

def InitialReportBook.recover (s : InitialReportBook) : List PieceBatch :=
  s.births.filterMap fun b =>
    if s.directory b.piece.key = some b.stamp then some ⟨b.piece,s.erased b.stamp⟩ else none

def InitialReportBook.inBounds (s : InitialReportBook) : Prop :=
  (∀ b ∈ s.births, b.stamp < s.next) ∧
  (∀ key stamp, s.directory key = some stamp → stamp < s.next) ∧
  (∀ stamp, s.next ≤ stamp → s.erased stamp = []) ∧
  (∀ key other stamp, s.directory key = some stamp → s.directory other = some stamp → key = other)

def normalizedInitialEdits (edits : List PieceEdit) : List PieceEdit :=
  initialSamplerEdits (edits.foldl InitialReportBook.step {}).recover

private def initialBirthsFrom (stamp : ℕ) : List PieceEdit → List InitialBirth
  | [] => []
  | .create key parents edges :: rest =>
    ⟨stamp,newPiece key parents edges⟩ :: initialBirthsFrom (stamp+1) rest
  | .remove _ :: rest | .eraseEdge _ _ :: rest => initialBirthsFrom stamp rest

def InitialReportBook.emitBirth (book : InitialReportBook) (b : InitialBirth) : Option PieceEdit :=
  if book.directory b.piece.key = some b.stamp then
    some (.create b.piece.key b.piece.parent (b.piece.live.filter fun e => !(book.erased b.stamp).contains e.id))
  else none

end AdaptiveRefresh.Main.Reduction


