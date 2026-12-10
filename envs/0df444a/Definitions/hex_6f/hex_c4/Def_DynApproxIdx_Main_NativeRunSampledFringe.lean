-- Prove2me | Definitions.hex_6f.hex_c4.Def_DynApproxIdx_Main_NativeRunSampledFringe
-- name    : DynApproxIdx_Main_NativeRunSampledFringe
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:50:26.712066+00:00
-- url     : https://prove2.me/theorems/6fc4d19b-57df-5414-a584-093e01554e27
-- title:
--   Run a complete randomized substring fringe on any word tape
-- statement:
--   One linked word-RAM segment prepares the partition for a serialized fringe and compresses the fringe with those exact choices. It returns the canonical vocabulary and output descriptor slab, retains the marked query cache, and consumes precisely the chronological request transcript.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Shared-vocabulary substring recompression on a word RAM.

import Definitions.hex_50.hex_0d.Def_DynApproxIdx_Main_NativeRealizeArmPartition

namespace DynApproxIdx.Main.NativeRunSampledFringe
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringCompression NativeNumericFormation NativeNumericBatch
open NativeReadyPartitionInvocation NativeRealizeArmPartition NativeSampledFringeArm

def bound (a : Invocation) :=
  NativePrepareSerializedSidePlan.cost a.job.n+
    ((NativeExecuteJournaledArm.program a.job.mode).emit.size+2)*(budget a.job.N a.job.n+23)

structure Args (σ w N base top : ℕ) (a : Invocation) (p : Planes) (perm temp : Cache) (c : Config w) : Prop where
  positive : 0<w
  sideWidth : NativePrepareSerializedSidePlan.Budget σ w
  computeWidth : 8*((NativeExecuteJournaledArm.program a.job.mode).degree+1)*Nat.clog 2 (σ+3) ≤ w
  baseFits : base≤2^w
  cacheLayout : Layout (cap σ) N base p
  separate : Disjoint a p N top
  recordBelowCache : a.header+11 ≤ p.persistentSide
  ready : a.ready (cap σ) (hypothetical a (TemporarySideJournal.observe c))
  ids : ∀j∈a.job.plan.items,j.1<N ∧ (c.mem (a.job.plan.sideBase+j.1)).toNat≤1
  topFloor : base ≤ top
  topCap : top+2*a.job.n < cap σ
  planeCap : a.job.plan.sideBase+N ≤ a.job.plan.dst
  packetCap : a.job.plan.dst+3*a.job.n ≤ p.persistentSide
  signFits : 2*(a.job.plan.dst+3*a.job.n)<2^w
  r40 : (c.mem 40).toNat=p.persistentSide
  r41 : (c.mem 41).toNat=p.persistentFlag
  r42 : (c.mem 42).toNat=p.querySide
  r43 : (c.mem 43).toNat=p.queryFlag
  r60 : (c.mem 60).toNat=top
  persistent : cached c.mem p.persistentSide p.persistentFlag N perm
  temporary : cached c.mem p.querySide p.queryFlag N temp

def Spec := ∀ (σ w N base top pc : ℕ) (a : Invocation) (p : Planes) (perm temp : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Args σ w N base top a p perm temp c → At P pc (program pc a.job.mode) → c.pc=pc →
  let b:=chosenArm a p perm temp ω c.coinPos
  let v:=visit p perm ω (a.job.plan.items.map Prod.fst) temp c.coinPos
  ∃ (cost words : ℕ) (L : List ParseSymbol) (ghost : NatState),
    cost ≤ bound a ∧ words ≤ wordCharge a.job.N*a.job.n ∧ let d:=run P ω c cost
    d.pc=NativePrepareSerializedSidePlan.endAt pc+(NativeExecuteJournaledArm.program a.job.mode).emit.size ∧
    Matches ghost (view d) ∧ b.output (cap σ) words L ghost ∧ d.coinPos=v.coins ∧
    cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N v.cache ∧
    (d.mem 60).toNat=top+v.log.length ∧ logAt top v.log (TemporarySideJournal.observe d).mem ∧
    d.input=c.input ∧ d.output=c.output ∧
    (∀j<cost,¬IsCompleted P (run P ω c j)) ∧ ∀j ≤ cost,usedCells (run P ω c j) ≤ usedCells c+↑cost+↑(7*a.job.n)

end DynApproxIdx.Main.NativeRunSampledFringe


