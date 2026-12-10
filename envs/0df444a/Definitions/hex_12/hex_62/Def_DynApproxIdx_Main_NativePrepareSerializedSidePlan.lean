-- Prove2me | Definitions.hex_12.hex_62.Def_DynApproxIdx_Main_NativePrepareSerializedSidePlan
-- name    : DynApproxIdx_Main_NativePrepareSerializedSidePlan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:44:36.832736+00:00
-- url     : https://prove2.me/theorems/1262f9f7-de34-576a-8ae8-2983ee772b50
-- title:
--   Prepare random-side choices directly from a serialized fringe job
-- statement:
--   Starting from a serialized compact substring job, the physical word RAM loads its fields, builds the requests, and materializes their journaled bits. If the chosen bits agree with the job’s planned partition, the resulting machine state is ready for the native compression call.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Physical substring recompression and query-side cache lifetime.

import Definitions.hex_02.hex_9b.Def_DynApproxIdx_Main_NativeReadyPartitionInvocation

namespace DynApproxIdx.Main.NativePrepareSerializedSidePlan
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringPassInput NativeOrderedLookup SignatureArena
open NativeReadyPartitionInvocation

def afterLoad (pc : ℕ) := pc+NativePartitionArmArguments.program.emit.size
def code (pc : ℕ) : Program :=
  NativePartitionArmArguments.program.emit.code pc ++ NativePreparePartitionPlane.code (afterLoad pc)
def cost (n : ℕ) :=
  13*(NativePartitionArmArguments.program.emit.size+2)+(NativeSideRequestInput.program.emit.size+2)*(6*n+4)+
    2*(NativePreparePartitionPlane.cursors.emit.size+2)+NativeReadSideBatch.charge*n+3
def endAt (pc : ℕ) := NativeReadSideBatch.endAt (NativePreparePartitionPlane.scanAt (afterLoad pc))

def Budget (σ w : ℕ) :=
  8*(NativePartitionArmArguments.program.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeSideRequestInput.program.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativePreparePartitionPlane.cursors.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(route.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeMaterializedQuerySide.save.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeReadSideBatch.advance.degree+1)*Nat.clog 2 (σ+3) ≤ w

def Spec := ∀ (σ w N base topLog pc : ℕ) (a : Invocation) (p : Planes) (perm temp : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  let g:=a.job.plan
  let v:=visit p perm ω (g.items.map Prod.fst) temp c.coinPos
  0<w → Budget σ w → base≤2^w → Layout (cap σ) N base p → Disjoint a p N topLog →
  a.ready (cap σ) (hypothetical a (TemporarySideJournal.observe c)) →
  (∀b∈g.items,b.1<N ∧ (c.mem (g.sideBase+b.1)).toNat≤1) →
  (∀b∈g.items,(perm b.1).or (v.cache b.1)=some (a.job.side b.1)) →
  base ≤ topLog → topLog+2*g.items.length < cap σ → g.sideBase+N ≤ g.dst →
  g.dst+3*g.items.length ≤ p.persistentSide → 2*(g.dst+3*g.items.length)<2^w →
  (c.mem 40).toNat=p.persistentSide → (c.mem 41).toNat=p.persistentFlag →
  (c.mem 42).toNat=p.querySide → (c.mem 43).toNat=p.queryFlag → (c.mem 60).toNat=topLog →
  At P pc (code pc) → c.pc=pc → cached c.mem p.persistentSide p.persistentFlag N perm → cached c.mem p.querySide p.queryFlag N temp →
  ∃ k,k ≤ cost g.items.length ∧ let d:=run P ω c k
    d.pc=endAt pc ∧ a.ready (cap σ) (TemporarySideJournal.observe d) ∧ d.coinPos=v.coins ∧
    cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N v.cache ∧
    (d.mem 60).toNat=topLog+v.log.length ∧ logAt topLog v.log (TemporarySideJournal.observe d).mem ∧
    d.input=c.input ∧ d.output=c.output ∧
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,usedCells (run P ω c j) ≤ usedCells c+↑k+↑(7*g.items.length)
end DynApproxIdx.Main.NativePrepareSerializedSidePlan


