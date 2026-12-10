-- Prove2me | Definitions.hex_33.hex_2c.Def_DynApproxIdx_Main_NativeSampledPairFrame
-- name    : DynApproxIdx_Main_NativeSampledPairFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:59:27.428165+00:00
-- url     : https://prove2.me/theorems/332c3c4a-36bc-59a5-bd54-0c4c67795ef4
-- title:
--   Preserve the surrounding layer across sampled two-fringe compression
-- statement:
--   The complete sampled two-fringe program preserves the enclosing cursor, header pointer and every high address outside the region reserved for the heap, output slabs, header publications and the query-side writes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_8c.hex_2d.Def_DynApproxIdx_Main_NativeRunSampledFringePair
import Definitions.hex_82.hex_a6.Def_DynApproxIdx_Main_NativeBothFringeSideFrame

namespace DynApproxIdx.Main.NativeRunSampledFringePair
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeSubstringCompression NativeNumericBatch NativeNumericFormation NumericParsePass
open NativeJointFringePartition NativePrepareBothFringeSides

def FrameSpec := ∀ (σ w N base top pc : ℕ) (a : Batch) (p : Planes) (perm temp : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Args σ w N base top a p perm temp c →
  8*((NativeExecuteJournaledPair.program a.left.job.mode).degree+1)*Nat.clog 2 (σ+3) ≤ w →
  a.left.header+11 ≤ p.persistentSide → At P pc (program pc a.left.job.mode) → c.pc=pc →
  let b:=Joint a p perm temp ω c.coinPos
  let v:=visit p perm ω (ids a.left++ids a.right) temp c.coinPos
  ∃ (cost wl wr start : ℕ) (u ghost : NatState) (L L' : List ParseSymbol),
    let f:=b.left
    let next:=advance b.right (pack f.job.t f.job.rows).2 L (f.job.top+wl) start
    cost ≤ bound a ∧ wl+wr ≤ wordCharge a.N*a.n ∧ let d:=run P ω c cost
    d.pc=endAt pc+(NativeExecuteJournaledPair.program f.job.mode).emit.size ∧
    Matches ghost (view d) ∧ f.output (cap σ) wl L u ∧ start=u.mem 61 ∧ b.left.partition=b.right.partition ∧
    next.output (cap σ) wr L' ghost ∧ ghost.mem (f.header+9)=start ∧ ghost.mem (f.header+10)=f.job.rows.length ∧
    wordsAt ghost.mem start (named f.job.w f.job.t f.job.rows) ∧
    d.coinPos=v.coins ∧ cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N v.cache ∧
    (d.mem 60).toNat=top+v.log.length ∧ logAt top v.log (observe d).mem ∧
    d.input=c.input ∧ d.output=c.output ∧ d.mem 23=c.mem 23 ∧ d.mem 63=c.mem 63 ∧
    (∀i,128 ≤ i → (i < f.job.top ∨ f.job.top+(wl+wr) ≤ i) →
      (i < f.job.plan.dst ∨ f.job.last ≤ i) → (i < f.header+3 ∨ f.header+11 ≤ i) →
      (∀j∈ids a.left++ids a.right,i≠f.job.plan.sideBase+j) → (i < top ∨ top+v.log.length ≤ i) →
      i∉v.log → d.mem i=c.mem i) ∧ (∀j<cost,¬IsCompleted P (run P ω c j)) ∧
    ∀j≤cost,usedCells (run P ω c j) ≤ usedCells c+↑cost+↑(7*(a.left.job.n+a.right.job.n))

end DynApproxIdx.Main.NativeRunSampledFringePair


