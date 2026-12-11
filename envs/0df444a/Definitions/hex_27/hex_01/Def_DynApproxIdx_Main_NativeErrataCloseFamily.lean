-- Prove2me | Definitions.hex_27.hex_01.Def_DynApproxIdx_Main_NativeErrataCloseFamily
-- name    : DynApproxIdx_Main_NativeErrataCloseFamily
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:54:27.985547+00:00
-- url     : https://prove2.me/theorems/2701b4b7-b127-5566-82f0-9c6a22df29be
-- title:
--   Push all staged children of an errata family onto its physical stack
-- statement:
--   The native program restores the pending stack and pushes each populated queue. The resulting children agree with the exact pruned expansion.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ad.hex_e0.Def_DynApproxIdx_Main_NativeErrataFamilyQueueSetup
import Definitions.hex_4f.hex_03.Def_DynApproxIdx_Main_NativeErrataFamilyQueueOrder

namespace DynApproxIdx.Main.NativeErrataCloseFamily
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeErrataTaskStackIO (slot layout)
open NativeErrataResidentTaskStack (Resident Stored)
open NativeErrataChildQueues (Queue total finalOrder Valid)
open NativeErrataFamilyQueueSetup (offsets)
open NativeErrataFamilyQueueOrder (queues)
open NativeErrataPruneCatalogTasks (keep prune)

def restore := NativeErrataCallFrame.restore 30 [59,61]
def program := Cmd.seq restore (NativeErrataChildQueues.program offsets)
def work (qs : List Queue) := 2+(qs.map fun q=>21*q.children.length+3).sum

structure Input (edit : Bool) (R frame base budget lowerReach reach : ℕ) (db : List ErrataBuckets.Entry)
    (qs : List Queue) (pending : List Resident) (s : NatState) : Prop where
  bounds : 128 ≤ frame ∧ frame+32<R ∧ 128 ≤ base ∧ slot base (total qs+pending.length)<R
  frameReg : s.mem 63=frame
  stackAt : wordsAt s.mem (frame+30) [base,pending.length]
  stackContents : Stored base s pending
  queueOffsets : qs.map Queue.offset=offsets
  queueData : ∀q∈qs,Valid R frame base (total qs+pending.length) s q
  active : keep db=true
  queueTasks : qs.map (fun q=>q.children.map Resident.task)=queues edit budget lowerReach reach db

def Spec : Prop :=
  (∀ (edit : Bool) (R frame base budget lowerReach reach : ℕ) (db : List ErrataBuckets.Entry) (qs : List Queue)
    (pending : List Resident) (s : NatState),Input edit R frame base budget lowerReach reach db qs pending s →
    let children:=finalOrder qs []
    ∃ d,BEval R program s (work qs) d ∧ layout base (children++pending).length frame d ∧ Stored base d (children++pending) ∧
      children.map Resident.task=(prune edit (.layer budget lowerReach (reach+1) db)).2 ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → (j < slot base pending.length ∨ slot base (total qs+pending.length)≤j) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeErrataCloseFamily


