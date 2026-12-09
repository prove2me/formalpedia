-- Prove2me | Definitions.hex_88.hex_b1.Def_DynApproxIdx_Main_NativeSnapshotHistory
-- name    : DynApproxIdx_Main_NativeSnapshotHistory
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:15:35.66719+00:00
-- url     : https://prove2.me/theorems/88b12cf6-e1d6-5bf0-8af7-ec244b9eadab
-- title:
--   Time-indexed persistent native snapshot history
-- statement:
--   One worker stores a launch configuration and its first completing instruction count. Its physical image at each age expresses the exact saved PC and all non-log memory at the scheduled source step, while a separately represented open log continues receiving external edits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical phase-boundary invariant for asynchronous FIFO replay.

import Definitions.hex_8c.hex_59.Def_DynApproxIdx_Main_NativeRotationArenas
import Definitions.hex_8a.hex_34.Def_DynApproxIdx_Main_PhaseSlicing

namespace DynApproxIdx.Main.NativeFIFO.SnapshotArenas
open DynBrooks

/-- Launch data of one physical worker, retained while its input arrays are
consumed and fresh external edits fill its other log. -/
structure History (w : ℕ) where
  swapped : Bool
  previousScale : ℕ
  origin : Config w
  total : ℕ

namespace History

def quota (scale : ℕ) := 131072*(1+Nat.clog 2 scale)
def first (scale : ℕ) := (phaseLength scale+1)/2
def remaining {w : ℕ} (h : History w) (scale age : ℕ) :=
  PhaseSlicing.remaining (first scale) (quota scale) h.total age
def spent {w : ℕ} (h : History w) (scale age : ℕ) := h.total-h.remaining scale age
def ready {w : ℕ} (h : History w) (scale age : ℕ) :=
  PhaseSlicing.ready (first scale) (quota scale) h.total age
def atStep {w : ℕ} (h : History w) (i : ℕ) : Config w :=
  run seededSnapshot (fun _=>0) h.origin i

/-- The first completing uninterrupted worker run, including the occupancy of
every prefix and its actual launch seed. -/
structure Launch {w : ℕ} (h : History w) (k : ℕ) (σ : List Op) (f : FrozenTask) (scale : ℕ) : Prop where
  scaleMin : 2 ≤ scale
  previousFit : h.previousScale ≤ maxLen k σ
  currentFit : scale ≤ maxLen k σ
  drift : h.previousScale ≤ scale+phaseLength h.previousScale
  base : f.base.length ≤ h.previousScale
  arrivals : f.logRev.length ≤ phaseLength h.previousScale
  seed : Seed (physical w h.swapped) h.origin f.base f.logRev.reverse
  frozen : Frozen (physical w h.swapped) h.origin f.base f.logRev.reverse
  clear : EditArray h.origin (physical w h.swapped).active (physical w h.swapped).size f.view.length []
  confined : Confined (physical w h.swapped) h.origin
  deadline : h.total ≤ first scale * quota scale
  running : ∀ i < h.total,jobRunning seededSnapshot (h.atStep i)
  completed : IsCompleted seededSnapshot (h.atStep h.total)
  input : ∀ i ≤ h.total,(h.atStep i).input=[]
  peak : ∀ i ≤ h.total,usedCells (h.atStep i) ≤ (147+4*f.base.length+7*f.logRev.length+45*(2^Nat.clog 2 f.logRev.length):ℕ)

/-- At the indicated phase age the saved worker PC and every non-log word
agree with the original run at its scheduled time. The open log is instead
represented by the edits already received from the host. -/
structure AtAge {w : ℕ} (h : History w) (R : Program) (scale age : ℕ) (f : FrozenTask)
    (edits : List Op) (c : BankConfig w) : Prop where
  pointers : Pointers (physical w h.swapped) c.cpu.mem
  workQuota : c.cpu.mem Reg.workQuota=BitVec.ofNat w (quota scale)
  workReady : c.cpu.mem Reg.workReady=(if h.ready scale age then 1 else 0)
  marks : SourcePCMarks c (workerMarks R) seededSnapshot.length (h.atStep (h.spent scale age)).pc
  bank : ∀ i,¬inSpan (physical w h.swapped).active (physical w h.swapped).size i →
    c.cells (snapshotBank,i)=(h.atStep (h.spent scale age)).mem i
  log : EditArray (workerView c 0) (physical w h.swapped).active (physical w h.swapped).size f.view.length edits

end History
end DynApproxIdx.Main.NativeFIFO.SnapshotArenas


