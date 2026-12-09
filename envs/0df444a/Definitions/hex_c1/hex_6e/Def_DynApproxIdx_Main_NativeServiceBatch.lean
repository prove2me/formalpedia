-- Prove2me | Definitions.hex_c1.hex_6e.Def_DynApproxIdx_Main_NativeServiceBatch
-- name    : DynApproxIdx_Main_NativeServiceBatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:36:21.028534+00:00
-- url     : https://prove2.me/theorems/c16e96e5-9212-587e-addc-6039a0bbb575
-- title:
--   Representation and source-job return contracts for the native FIFO service loop
-- statement:
--   From a represented snapshot and FIFO, physical service dispatch and terminating background jobs execute exactly the edit sequence prescribed by the deferred queue. The final physical cursor, three-bank FIFO, remaining credit and source invariant agree with the abstract next queue. With at most J ticks per background job, the interval reaches reclamation in at most (29+J) times the number of issued edits plus 29 ticks. Staging adds at most three cells at any point in the whole interval. The indexed letters are recovered directly from the actual two-word records produced by the frozen snapshot worker.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Servicing an implicit snapshot and the chronological queue of external edits.

import Definitions.hex_37.hex_ed.Def_DynApproxIdx_Main_FIFOServiceImage
namespace DynApproxIdx.Main.NativeFIFO.ServiceBatch
open DynBrooks ServiceImage
/-- Encoding shared by the external edit queue and the virtual source header. -/
def slot (w : ℕ) : Op→QueueSlot w
  | .ins i x => ⟨0,BitVec.ofNat w i,BitVec.ofNat w x⟩
  | .del i => ⟨1,BitVec.ofNat w i,0⟩
  | .qry _ _ => default
/-- The actual staging registers, sparse FIFO, and readable snapshot during one
service interval. The snapshot is accessed only with positive service credit. -/
structure Ready {w} (k : ℕ) (T : List ℕ) (bg : Fin 3) (c : BankConfig w) (i h q : ℕ) (pending : List Op) : Prop where
  one : c.cpu.mem Reg.one=1
  zero : c.cpu.mem Reg.zero=0
  two : c.cpu.mem Reg.two=2
  three : c.cpu.mem Reg.three=3
  queueOne : c.cpu.mem (Reg.queueBase+2)=1
  queueZero : c.cpu.mem (Reg.queueBase+3)=0
  bgBank : c.cpu.mem Reg.background=BitVec.ofNat w bg.val
  budget : c.cpu.mem Reg.service=BitVec.ofNat w q
  cursor : c.cpu.mem Reg.snapCursor=BitVec.ofNat w i
  limit : c.cpu.mem Reg.snapLimit=BitVec.ofNat w (snapshotJobs k T)
  scale : c.cpu.mem Reg.scale=BitVec.ofNat w (max T.length (2^k))
  size : c.cpu.mem Reg.baseLength=BitVec.ofNat w T.length
  head : c.cpu.mem Reg.head=BitVec.ofNat w h
  tail : c.cpu.mem Reg.tail=BitVec.ofNat w (h+pending.length)
  queue : ∀ a,queueRead c.cells queueBank a=if h≤a then ((pending.map (slot w))[a-h]?).getD default else default
  edits : ∀ o∈pending,keepsOp false o=true
  text : 0<q → ∀ j<T.length,c.cells (snapshotBank,(c.cpu.mem Reg.nextText+BitVec.ofNat w (2*j+2)).toNat)=BitVec.ofNat w (T[j]?.getD 0)
/-- The available source edits, in exactly the order in which the compiled
service loop can present them. -/
def waiting (k : ℕ) (T : List ℕ) (i : ℕ) (pending : List Op) : List Op :=
  snapshotBatch k T i (snapshotJobs k T-i)++pending
/-- A local specification already verified for the native service dispatcher. -/
def PhysicalDispatch : Prop := ∀ (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (bg : Fin 3) (q i limit s n h tail : ℕ) (pc : u.cpu.pc=address R cap slice .serve)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (two : u.cpu.mem Reg.two=2) (three : u.cpu.mem Reg.three=3)
    (qo : u.cpu.mem (Reg.queueBase+2)=1) (qz : u.cpu.mem (Reg.queueBase+3)=0)
    (back : u.cpu.mem Reg.background=BitVec.ofNat w bg.val) (svc : u.cpu.mem Reg.service=BitVec.ofNat w q)
    (cur : u.cpu.mem Reg.snapCursor=BitVec.ofNat w i) (lim : u.cpu.mem Reg.snapLimit=BitVec.ofNat w limit)
    (scale : u.cpu.mem Reg.scale=BitVec.ofNat w s) (base : u.cpu.mem Reg.baseLength=BitVec.ofNat w n)
    (hd : u.cpu.mem Reg.head=BitVec.ofNat w h) (tl : u.cpu.mem Reg.tail=BitVec.ofNat w tail)
    (slot : h<tail → let tag:=(queueRead u.cells queueBank h).tag;tag=0 ∨ tag=1)
    (fit : max 2 (max q (max i (max limit (max s (max n (max h tail))))))<2^(w-1)),
    let L:=program R cap slice;let loc:=address R cap slice
    ∃ t≤29,let d:=bankRun L ω u t
      Dispatch loc u d bg q i limit s n h tail ∧ d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧
      ∀ j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card+3
/-- A terminating background source job, with a bound on native ticks and
resident cells, completes and returns to the service loop. Registers and banks
outside this source's own memory and mark range are framed. -/
def JobReturns {w} (L : BankProgram) (loc : Label→ℕ) (ω : ℕ→BitVec w) (bg : Fin 3) (J B : ℕ)
    (plan : List Op) (P : List Op→BankConfig w→Prop) : Prop :=
  ∀ prior c d o,prior++[o] <+: plan → P prior c → c.cpu.pc=loc .serve → (∃t≤29, bankRun L ω c t=d) →
    (∃ q i limit s n h tail,Dispatch loc c d bg q i limit s n h tail) →
    d.cpu.input=c.cpu.input → d.cpu.output=c.cpu.output → d.cpu.coinPos=c.cpu.coinPos →
    d.cpu.pc=loc (.jobImage bg) → keepsOp false o=true → (∀ v,JobInput d (feed v o.words) o.words) →
    ∃ t≤J,let v:=bankRun L ω d t
      v.cpu.pc=loc .serve ∧ P (prior++[o]) v ∧ v.cpu.input=d.cpu.input ∧ v.cpu.output=d.cpu.output ∧
      (∀ r,22≤r → r<128 → v.cpu.mem r=d.cpu.mem r) ∧ v.cpu.mem Reg.one=d.cpu.mem Reg.one ∧
      v.cpu.mem Reg.zero=d.cpu.mem Reg.zero ∧ (∀ b:ℕ,3≤b → ∀a,v.cells (b,a)=d.cells (b,a)) ∧
      v.cells.support.card≤B ∧ ∀ j≤t,(bankRun L ω d j).cells.support.card≤B+3
end DynApproxIdx.Main.NativeFIFO.ServiceBatch


