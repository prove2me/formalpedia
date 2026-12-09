-- Prove2me | Definitions.hex_48.hex_8e.Def_DynApproxIdx_Main_NativePhaseBoundary
-- name    : DynApproxIdx_Main_NativePhaseBoundary
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:24:21.086163+00:00
-- url     : https://prove2.me/theorems/488e2188-5d29-5e96-9d33-310a0cba1511
-- title:
--   Reached physical boundary across FIFO phases
-- statement:
--   The concrete state simultaneously represents the two virtual transcripts, persistent frozen and open snapshot arrays, the original source-step histories, FIFO head and tail, retirement sweep, all permanent supervisor registers and the unallocated sparse banks. Its initializer records exactly how much virtual work has been done at every zero-credit boundary, or its first completion and ready flag after service starts.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical phase-boundary invariant for asynchronous FIFO replay.

import Definitions.hex_88.hex_b1.Def_DynApproxIdx_Main_NativeSnapshotHistory
import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary
import Definitions.hex_5f.hex_8e.Def_DynApproxIdx_Main_NativeInitDispatch

namespace DynApproxIdx.Main.NativeFIFO
open DynBrooks SnapshotArenas

/-- Permanently loaded supervisor constants used by dispatch, deferred replay,
rotation and reclamation. -/
def phaseFixed (k cap slice w : ℕ) : List (ℕ×ℕ) :=
  [(4,1),(5,0),(34,2^k),(36,1),(37,0),(38,cap),(45,7),(46,8),(51,0),(52,1),(66,1),(67,0),
   (80,k),(81,0),(83,cap),(84,2),(85,3),(86,5),(87,7),(88,8),(89,2^(w-5)),(101,slice),(114,131072),(115,2^w-1)]

def editSlot (w : ℕ) : Op→QueueSlot w
  | .ins i x=>⟨0,BitVec.ofNat w i,BitVec.ofNat w x⟩
  | .del i=>⟨1,BitVec.ofNat w i,0⟩
  | .qry _ _=>default

/-- While the initializer is pending, the native machine has executed exactly
one quota in each preceding round and has consumed no background edit. On
completion its first blocked source time and the distinguishing ready test
remain available even after the bank starts serving edits. -/
def InitializerAt {w : ℕ} (R : Program) (k scale slice age : ℕ) (η : ℕ→BitVec w) (bg : Fin 3)
    (id : ℕ) (seen : ℕ→ℕ→ℕ) (background : List Op) (c : BankConfig w) : Prop :=
  let initial:=initConfig w [k,scale];let used:=age*slice;let x:=run R η initial used;let first:=History.first scale
  (c.cpu.mem Reg.initReady=0 ∧ age < first ∧ background=[] ∧ (∀ i < used,jobRunning R (run R η initial i)) ∧
    LaneBank R bg seen id c x ∧ x.input.length ≤ 2 ∧ InitDispatch.Saved c x.input) ∨
  (c.cpu.mem Reg.initReady=1 ∧ ∃ n, (∀ i < n,jobRunning R (run R η initial i)) ∧ IsCompleted R (run R η initial n) ∧
    PhaseSlicing.ready first slice n age=true ∧ ∃ y,stateAt R η [k,scale] (background.map Op.words) background.length=some y ∧
      IsCompleted R y ∧ LaneBank R bg seen id c y)

/-- The reached boundary retains the immutable worker seed and the elapsed
work counters, the measured retirement state, exact FIFO offsets, and the
permanent registers, together with the observable two-source boundary. -/
def PhysicalBoundary {w : ℕ} (cst : ℝ) (e : ℕ) (K : ℝ) (R : Program) (cap slice k : ℕ) (σ : List Op)
    (last i : ℕ) (ω v : ℕ→BitVec w) (c : BankConfig w) : Prop :=
  let p:=onlineReplay k cap σ i;let A:=liveScript k σ (i+1);let B:=backgroundScript k σ (i+1)
  let m:=retiredCells (program R cap slice) ω k σ B.start;let b:=retiringScale k σ B.start;let q:=phaseLength p.1.baseSize
  let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
  let file:={c with cpu:={c.cpu with mem:=fun j=>c.cpu.mem (Reg.queueBase+j)}}
  LaneBoundary R cap slice k σ last i v c ∧
  (∀ a val,(a,val)∈phaseFixed k cap slice w → c.cpu.mem a=BitVec.ofNat w val) ∧
  (∃ h : History w,h.previousScale=prefixSize k σ A.start ∧ h.Launch k σ p.1.frozen p.1.baseSize ∧
    h.AtAge R p.1.baseSize p.1.age p.1.frozen p.1.logRev.reverse c) ∧
  InitializerAt R k p.1.baseSize slice p.1.age (laneWords B.tag v) p.1.roles.background B.tag seen p.2.background c ∧
  c.cpu.mem Reg.frozenCount=BitVec.ofNat w p.1.frozen.logRev.length ∧
  c.cpu.mem Reg.snapLimit=BitVec.ofNat w (2*p.1.baseSize-p.1.baseLength) ∧
  (∃ h,h+p.1.queue.edits.length=p.1.logRev.length ∧ QueuePhysical file queueBank h (p.1.queue.edits.map (editSlot w))) ∧
  c.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota m q) ∧ (bankKeys c p.1.roles.retired.val).card=m-sweptSlots m q p.1.age ∧
  m+1 < 2^(w-1) ∧ (m:ℝ) ≤ K*b*scaleWork cst e k b ∧ (∀ b>6,∀ a,c.cells (b,a)=0)

end DynApproxIdx.Main.NativeFIFO


