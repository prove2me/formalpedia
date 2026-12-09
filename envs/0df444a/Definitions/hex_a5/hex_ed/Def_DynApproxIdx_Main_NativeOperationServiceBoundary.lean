-- Prove2me | Definitions.hex_a5.hex_ed.Def_DynApproxIdx_Main_NativeOperationServiceBoundary
-- name    : DynApproxIdx_Main_NativeOperationServiceBoundary
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:26:09.811374+00:00
-- url     : https://prove2.me/theorems/a5ed6c41-2254-5e4f-8fd7-6f4a45aa3eb6
-- title:
--   A concrete inter-stage invariant at the deferred-service dispatcher
-- statement:
--   The preceding stage executes the real input, live job, snapshot and source initialization. The next stage consumes the represented queue and worker, sweeps the physical retired bank and performs any required rotation. Their interface includes actual phase clocks, complete bank and memory representations, all-tapes return information and the physical prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical phase-boundary invariant for asynchronous FIFO replay.

import Definitions.hex_48.hex_8e.Def_DynApproxIdx_Main_NativePhaseBoundary
import Definitions.hex_c1.hex_6e.Def_DynApproxIdx_Main_NativeServiceBatch
import Definitions.hex_d6.hex_dc.Def_DynApproxIdx_Main_NativePhaseClockImage

namespace DynApproxIdx.Main.NativeFIFO
open DynBrooks SnapshotArenas

/-- State just after the two initializer slices, before serving a released
snapshot or FIFO job. With zero credit an unfinished initializer may have
jumped through directly to the retirement block. -/
def ServiceBoundary {w : ℕ} (R : Program) (cap slice k : ℕ) (σ : List Op) (last i : ℕ)
    (ω v : ℕ→BitVec w) (o : Op) (c : BankConfig w) : Prop :=
  let loc:=address R cap slice;let p:=onlineReplay k cap σ i;let g:=p.2;let s:=p.1;let svc:=s.quota cap
  let A:=liveScript k σ (i+1);let B:=backgroundScript k σ (i+1);let L:=program R cap slice
  let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
  let edits:=releasedEdit (some o);let logs:=s.logRev.reverse++edits;let pending:=s.queue.edits++edits;let m:=retiredCells L ω k σ B.start
  let n:=TextScan.nextLength s.textLength o;let t:=prefixSize k σ A.start;let live:=g.live++[o]
  ((c.cpu.pc=loc .serve ∧ c.cpu.mem Reg.initReady=1) ∨ (c.cpu.pc=loc .sweep ∧ svc=0)) ∧ c.cpu.input=[] ∧
  (∀ a val,(a,val)∈phaseFixed k cap slice w → c.cpu.mem a=BitVec.ofNat w val) ∧ NativeClockHeader c s ∧
  c.cpu.mem 3=BitVec.ofNat w n ∧ c.cpu.mem Reg.newLength=BitVec.ofNat w n ∧
  c.cpu.mem Reg.openCount=BitVec.ofNat w logs.length ∧ c.cpu.mem Reg.frozenCount=BitVec.ofNat w s.frozen.logRev.length ∧
  (∃ h : History w,h.previousScale=prefixSize k σ A.start ∧ h.Launch k σ s.frozen s.baseSize ∧
    h.AtAge R s.baseSize (s.age+1) s.frozen logs c) ∧
  InitializerAt R k s.baseSize slice (s.age+1) (laneWords B.tag v) s.roles.background B.tag seen g.background c ∧
  (∃ x,stateAt R (laneWords A.tag v) [k,t] (live.map Op.words) live.length=some x ∧ IsCompleted R x ∧ LaneBank R s.roles.live seen A.tag c x) ∧
  (∃ h,h+pending.length=logs.length ∧ ServiceBatch.Ready k s.frozen.view s.roles.background c s.queue.cursor h svc pending) ∧
  c.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota m (phaseLength s.baseSize)) ∧
  (bankKeys c s.roles.retired.val).card=m-sweptSlots m (phaseLength s.baseSize) s.age ∧ (∀ b>6,∀ a,c.cells (b,a)=0)

/-- Source termination or an actually observed later external read. -/
def OperationReturns {w : ℕ} (L : BankProgram) (R : Program) (k d : ℕ) (ω v : ℕ→BitVec w) (c : BankConfig w) : Prop :=
  lanesFinish R k d w v ∨ ∃ j,BankCompleted L (bankRun L ω c j)

/-- Carry source, array, queue and counter representations across actual input
staging, live execution, and the two scheduled initializer slices. -/
def ToService {w : ℕ} (cst : ℝ) (e : ℕ) (K : ℝ) (R : Program) (cap slice k d : ℕ) (σ : List Op) (last : ℕ) (ω v : ℕ→BitVec w) : Prop :=
  let L:=program R cap slice;let st:=bankStateFrom L ω (bankComplete L ω (bankInit w [k]))
  ∀ i < last,∀ prev,st ((σ.map Op.words).take i)=some prev → PhysicalBoundary cst e K R cap slice k σ last i ω v prev →
    ∀ o,σ[i]?=some o → let start:=bankFeed prev o.words
    OperationReturns L R k d ω v start → ∃ t,let mid:=bankRun L ω start t
      (∀ j ≤ t,¬BankCompleted L (bankRun L ω start j)) ∧ ServiceBoundary R cap slice k σ last i ω v o mid

/-- From the concrete boundary at service, execute precisely the admitted
background jobs and retire the measured quota. A rotation additionally
reuses the freed bank and launches a fresh snapshot and background lane. -/
def FromService {w : ℕ} (cst : ℝ) (e : ℕ) (K : ℝ) (R : Program) (cap slice k d : ℕ) (σ : List Op) (last : ℕ) (ω v : ℕ→BitVec w) : Prop :=
  let L:=program R cap slice;let st:=bankStateFrom L ω (bankComplete L ω (bankInit w [k]))
  ∀ i < last,∀ prev,st ((σ.map Op.words).take i)=some prev → PhysicalBoundary cst e K R cap slice k σ last i ω v prev →
    ∀ o,σ[i]?=some o → let start:=bankFeed prev o.words
    ∀ t,let mid:=bankRun L ω start t
      (∀ j ≤ t,¬BankCompleted L (bankRun L ω start j)) → ServiceBoundary R cap slice k σ last i ω v o mid →
      OperationReturns L R k d ω v mid → ∃ c,bankComplete L ω mid=some c ∧ PhysicalBoundary cst e K R cap slice k σ last (i+1) ω v c

/-- A single uniform host-width choice under the compiler hypotheses for
a physical stage that uses the source-space coefficient. -/
def PhaseKernels (cst : ℝ) (e cap : ℕ)
    (P : ∀ {w : ℕ},ℝ→ℕ→ℝ→Program→ℕ→ℕ→ℕ→ℕ→List Op→ℕ→(ℕ→BitVec w)→(ℕ→BitVec w)→Prop) : Prop :=
  ∀ (K : ℝ) (d : ℕ) (R : Program),0<K → SourceLimit cst e K d R → ∃ cw : ℕ,
    ∀ k : ℕ,1 ≤ k → ∀ σ : List Op,ValidSeq σ → ∀ w,cw*widthReq k σ ≤ w → ∀ last ≤ σ.length,
    ∀ ω v,DemandMatches (demand R cap (initialSteps K) k σ last w) ω v → P cst e K R cap (initialSteps K) k d σ last ω v

end DynApproxIdx.Main.NativeFIFO


