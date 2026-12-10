-- Prove2me | Definitions.hex_ab.hex_26.Def_DynApproxIdx_Main_NativeRunSampledArmFrame
-- name    : DynApproxIdx_Main_NativeRunSampledArmFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:51:36.763674+00:00
-- url     : https://prove2.me/theorems/ab265413-98f3-5e5b-b28b-81f680777e3a
-- title:
--   Preserve the surrounding layer across one sampled fringe
-- statement:
--   The full one-arm randomized program preserves the enclosing cursor, header pointer and immutable high memory outside its compact arena and exact query-side writes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_6f.hex_c4.Def_DynApproxIdx_Main_NativeRunSampledFringe
import Definitions.hex_3c.hex_71.Def_DynApproxIdx_Main_NativeSampledArmFrame
import Definitions.hex_3a.hex_c8.Def_DynApproxIdx_Main_NativeSerializedSideFrame

namespace DynApproxIdx.Main.NativeRunSampledFringe
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringCompression NativeNumericFormation NativeNumericBatch
open NativeReadyPartitionInvocation NativeRealizeArmPartition NativeSampledFringeArm

def FrameSpec := ∀ (σ w N base top pc : ℕ) (a : Invocation) (p : Planes) (perm temp : Cache)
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
    d.input=c.input ∧ d.output=c.output ∧ d.mem 23=c.mem 23 ∧ d.mem 63=c.mem 63 ∧
    (∀i,128 ≤ i → (i < a.job.top ∨ a.job.top+words ≤ i) →
      (i < a.job.plan.dst ∨ a.job.last ≤ i) → (i < a.header+3 ∨ a.header+11 ≤ i) →
      (∀j∈a.job.plan.items.map Prod.fst,i≠a.job.plan.sideBase+j) → (i < top ∨ top+v.log.length ≤ i) →
      i∉v.log → d.mem i=c.mem i) ∧
    (∀j<cost,¬IsCompleted P (run P ω c j)) ∧ ∀j ≤ cost,usedCells (run P ω c j) ≤ usedCells c+↑cost+↑(7*a.job.n)


end DynApproxIdx.Main.NativeRunSampledFringe


