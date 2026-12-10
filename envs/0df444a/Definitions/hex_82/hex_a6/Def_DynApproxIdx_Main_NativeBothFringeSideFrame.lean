-- Prove2me | Definitions.hex_82.hex_a6.Def_DynApproxIdx_Main_NativeBothFringeSideFrame
-- name    : DynApproxIdx_Main_NativeBothFringeSideFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:56:59.20689+00:00
-- url     : https://prove2.me/theorems/82a6d2fe-1df4-5727-b7de-3e22a949aa1c
-- title:
--   Preserve surrounding memory during the two side preparations
-- statement:
--   Specify the complete scratch, side-table and journal frame of the two consecutive serialized preparations. The cursor movements preserve all other memory outside their explicit low registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_e0.hex_14.Def_DynApproxIdx_Main_NativePrepareBothFringeSides

namespace DynApproxIdx.Main.NativePrepareBothFringeSides
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeReadyPartitionInvocation NativeJointFringePartition NativeFringePhaseTransport

def FrameSpec := ∀ (σ w N base top pc : ℕ) (a : Batch) (p : Planes) (perm temp : Cache) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Args σ w N base top a p perm temp c → At P pc (code pc) → c.pc=pc →
  let b:=Joint a p perm temp ω c.coinPos
  let v:=visit p perm ω (ids a.left++ids a.right) temp c.coinPos
  ∃ k,k ≤ cost a ∧ let d:=run P ω c k
    d.pc=endAt pc ∧ b.ready (cap σ) (observe d) ∧ b.left.partition=b.right.partition ∧ d.coinPos=v.coins ∧
    cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N v.cache ∧
    (d.mem 60).toNat=top+v.log.length ∧ logAt top v.log (observe d).mem ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → (i < a.left.job.plan.dst ∨ a.left.job.plan.dst+3*(a.left.job.n+a.right.job.n) ≤ i) →
      (∀j∈ids a.left++ids a.right,i≠a.left.job.plan.sideBase+j) → (i < top ∨ top+v.log.length ≤ i) →
      i∉v.log → d.mem i=c.mem i) ∧
    (∀i,i<64 → i≠62 → i∉NativePrepareSerializedSidePlan.lowScratch → d.mem i=c.mem i) ∧
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,usedCells (run P ω c j) ≤ usedCells c+↑k+↑(7*(a.left.job.n+a.right.job.n))

end DynApproxIdx.Main.NativePrepareBothFringeSides


