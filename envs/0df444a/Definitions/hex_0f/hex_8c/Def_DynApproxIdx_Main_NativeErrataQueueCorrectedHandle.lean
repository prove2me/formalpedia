-- Prove2me | Definitions.hex_0f.hex_8c.Def_DynApproxIdx_Main_NativeErrataQueueCorrectedHandle
-- name    : DynApproxIdx_Main_NativeErrataQueueCorrectedHandle
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:43:48.756951+00:00
-- url     : https://prove2.me/theorems/0f8cc272-b4b9-5dbb-b027-a8b6304d24b2
-- title:
--   Enqueue an exact corrected payload from the current physical routing handle
-- statement:
--   The dispatch selects the same subtree or pivot in the correction table, takes its packed descriptor range, and appends the nonempty child to the task queue.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_76.hex_85.Def_DynApproxIdx_Main_NativeErrataCorrectedHandle
import Definitions.hex_a4.hex_5b.Def_DynApproxIdx_Main_NativeErrataQueuePayload

namespace DynApproxIdx.Main.NativeErrataQueueCorrectedHandle
open RangeTree.RAM NativeNumericFormation
open NativeErrataCorrectedHandle (Ready Frame)
open NativeErrataPushChildren (QueueAt)
open NativeErrataResidentTaskStack (Resident)
open NativeErrataQueuePayload (result)
open NativeErrataTaskStackIO (slot)
open NativeErrataSubtreeRanks (offset width)
open NativeErrataRoutingBuild (Job)
open WeightedGroups (Item mass)

def program (pivot : Bool) := Cmd.seq (NativeErrataCorrectedHandle.program pivot) NativeErrataQueuePayload.program

def Queued (frame queue : ℕ) (old : List Resident) (x : Resident) (s d : NatState) : Prop :=
  d.mem 63=frame ∧ QueueAt queue d (result old x) ∧ d.mem (frame+51)=(result old x).length ∧
  d.input=s.input ∧ d.output=s.output ∧
  ∀ j,128 ≤ j → j≠frame+51 → (j < slot queue old.length ∨ slot queue (old.length+1) ≤ j) → d.mem j=s.mem j

def Spec : Prop :=
  (∀ (R frame table start bank logBase j queue : ℕ) (bs : List Item) (ids : List ℕ) (trace : List Job) (job : Job)
    (old : List Resident) (x : Resident) (s : NatState),NativeErrataCorrectedHandle.Input false R frame table start bank s →
    (∀u,Ready false frame table start bank u → Frame s u →
      NativeErrataSubtreeRanks.Input R table start bank logBase j bs ids trace job u) →
    (∀u,u.mem 63=frame → u.mem 8=bank+offset bs job.1 → u.mem 9=width bs job.1 → Frame s u →
      NativeErrataQueuePayload.Input R frame queue old x u) →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 32 ∧ BEval R (program false) s cost d ∧ Queued frame queue old x s d) ∧
  (∀ (R frame table start bank i queue : ℕ) (bs : List Item) (ids : List ℕ) (old : List Resident) (x : Resident) (s : NatState),
    NativeErrataCorrectedHandle.Input true R frame table start bank s →
    (∀u,Ready true frame table start bank u → Frame s u → NativeErrataBucketInput.Input R table start bank i bs ids u) →
    (∀u,u.mem 63=frame → u.mem 8=bank+mass (bs.take i) → u.mem 9=bs[i]!.2 → Frame s u →
      NativeErrataQueuePayload.Input R frame queue old x u) →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 27 ∧ BEval R (program true) s cost d ∧ Queued frame queue old x s d) ∧
  ∀pivot,(program pivot).room
end DynApproxIdx.Main.NativeErrataQueueCorrectedHandle


