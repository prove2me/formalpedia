-- Prove2me | Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary
-- name    : DynApproxIdx_Main_NativeLaneBoundary
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:33:56.318185+00:00
-- url     : https://prove2.me/theorems/5df31f9e-bb56-5313-8aeb-4776424f512b
-- title:
--   Source-bank and FIFO representation at native external input boundaries
-- statement:
--   At a completed external input boundary, both source banks represent their canonical virtual histories. Each bank stores the proper full word memory, marked program counter and next lane coin index. The background source may be suspended partway through its initialization, in which case its pending header is saved. The native phase clock, role registers, frozen-log count and every queued edit agree with the online controller. The local bootstrap and one-round contracts require physical completion on terminating lanes and this representation whenever the corresponding boundary is reached.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical source and queue invariant used for qualitative replay refinement.

import Definitions.hex_ba.hex_56.Def_DynApproxIdx_Main_NativeReplayBounds

namespace DynApproxIdx.Main.NativeFIFO
open DynBrooks

/-- The active source's full word memory, persistent PC marks and next virtual
coin index agree at this reached scheduler state. -/
def LaneBank {w : ℕ} (R : Program) (bank : Fin 3) (seen : ℕ→ℕ→ℕ) (tag : ℕ)
    (c : BankConfig w) (s : Config w) : Prop :=
  SourcePCMarks c (sourceMarks R bank) R.length s.pc ∧ (∀ a,c.cells (bank.val,a)=s.mem a) ∧
  seen c.cpu.coinPos tag=s.coinPos

/-- The two source banks and the online queue at a completed external input
boundary. A background initializer may be suspended between source instructions,
including before its first instruction. Its remaining header is held in the
four saved initializer registers. Clock and pending-edit state use the actual
relocated core files and FIFO words. -/
def LaneBoundary {w : ℕ} (R : Program) (cap slice k : ℕ) (σ : List Op) (last i : ℕ)
    (v : ℕ→BitVec w) (c : BankConfig w) : Prop :=
  let A:=liveScript k σ (i+1);let B:=backgroundScript k σ (i+1);let p:=onlineReplay k cap σ i;
  let s:=prefixSize k σ A.start;let t:=prefixSize k σ B.start;
  let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen;
  let file : ℕ→BankConfig w:=fun b=>{c with cpu:={c.cpu with mem:=fun j=>c.cpu.mem (b+j)}};
  let slot : Op→QueueSlot w:=fun o=>match o with
    | .ins i x=>(⟨0,BitVec.ofNat w i,BitVec.ofNat w x⟩:QueueSlot w)
    | .del i=>⟨1,BitVec.ofNat w i,0⟩ | .qry _ _=>default;
  c.cpu.pc=address R cap slice .waitInput ∧ c.cpu.input=[] ∧ c.cpu.mem Reg.booting=0 ∧
  c.cpu.mem Reg.one=1 ∧ c.cpu.mem Reg.zero=0 ∧ c.cpu.mem Reg.two=BitVec.ofNat w 2 ∧
  PhaseClockHeader (file Reg.clockBase) p.1 ∧ c.cpu.mem 3=BitVec.ofNat w p.1.textLength ∧
  c.cpu.mem Reg.baseLength=BitVec.ofNat w p.1.baseLength ∧ c.cpu.mem Reg.openCount=BitVec.ofNat w p.1.logRev.length ∧
  c.cpu.mem Reg.snapCursor=BitVec.ofNat w p.1.queue.cursor ∧
  (∃ head,QueuePhysical (file Reg.queueBase) queueBank head (p.1.queue.edits.map slot)) ∧
  (∃ x,stateAt R (laneWords A.tag v) [k,s] (p.2.live.map Op.words) p.2.live.length=some x ∧
    IsCompleted R x ∧ LaneBank R p.1.roles.live seen A.tag c x) ∧
  (let η:=laneWords B.tag v;
    (c.cpu.mem Reg.initReady=0 ∧ p.2.background=[] ∧ ∃ n,let x:=run R η (initConfig w [k,t]) n;
      LaneBank R p.1.roles.background seen B.tag c x ∧ x.input.length≤2 ∧
      c.cpu.mem Reg.bgPending=BitVec.ofNat w x.input.length ∧
      ∀ a < x.input.length,c.cpu.mem (Reg.bgTag+a)=BitVec.ofNat w (x.input[a]?.getD 0)) ∨
    (c.cpu.mem Reg.initReady=1 ∧ ∃ x,stateAt R η [k,t] (p.2.background.map Op.words) p.2.background.length=some x ∧
      IsCompleted R x ∧ LaneBank R p.1.roles.background seen B.tag c x))

/-- Initialization reaches its first external read when the virtual histories
finish. Whenever that read is reached, both role banks and the FIFO have their
canonical initial representations. No source answer is assumed. -/
def LaneBoot {w : ℕ} (R : Program) (cap slice k d : ℕ) (σ : List Op) (last : ℕ) (ω v : ℕ→BitVec w) : Prop :=
  let c:=bankComplete (program R cap slice) ω (bankInit w [k]);
  (∀ x,c=some x → LaneBoundary R cap slice k σ last 0 v x) ∧ (lanesFinish R k d w v → ∃ x,c=some x)

/-- A single operation from an actually reached representation. Its returned
banks contain their successor source histories and its deferred edits realize
the updated FIFO. Terminating lanes ensure this one native round returns. -/
def LaneRound {w : ℕ} (R : Program) (cap slice k d : ℕ) (σ : List Op) (last : ℕ) (ω v : ℕ→BitVec w) : Prop :=
  let L:=program R cap slice;
  ∀ i < last, ∀ prev,bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take i)=some prev →
    LaneBoundary R cap slice k σ last i v prev → ∀ o,σ[i]?=some o → let c:=bankComplete L ω (bankFeed prev o.words);
    (∀ x,c=some x → LaneBoundary R cap slice k σ last (i+1) v x) ∧ (lanesFinish R k d w v → ∃ x,c=some x)

/-- Uniform width under the compiler's input hypotheses. The selected local
condition refers to either bootstrap or a single external round. -/
def LaneKernels (c : ℝ) (e cap : ℕ)
    (P : ∀ {w : ℕ},Program→ℕ→ℕ→ℕ→ℕ→List Op→ℕ→(ℕ→BitVec w)→(ℕ→BitVec w)→Prop) : Prop :=
  ∀ (K : ℝ) (d : ℕ) (R : Program),0<K → SourceLimit c e K d R → ∃ cw : ℕ,
    ∀ k : ℕ,1≤k → ∀ σ : List Op,ValidSeq σ → ∀ w,cw*widthReq k σ≤w → ∀ last≤σ.length,
    CurrentCopies k σ d w last → ∀ ω v,DemandMatches (demand R cap (initialSteps K) k σ last w) ω v →
      P R cap (initialSteps K) k d σ last ω v

end DynApproxIdx.Main.NativeFIFO


