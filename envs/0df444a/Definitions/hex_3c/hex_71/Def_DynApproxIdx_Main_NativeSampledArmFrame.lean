-- Prove2me | Definitions.hex_3c.hex_71.Def_DynApproxIdx_Main_NativeSampledArmFrame
-- name    : DynApproxIdx_Main_NativeSampledArmFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:49:00.214336+00:00
-- url     : https://prove2.me/theorems/3c7125bd-7296-54f6-be7b-527c83574e4b
-- title:
--   Preserve the enclosing layer’s memory during the sampled fringe continuation
-- statement:
--   The compiled continuation preserves the enclosing cursor, header pointer, and all high cells outside its allocated heap, descriptor workspace and output header slots.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_12.hex_51.Def_DynApproxIdx_Main_NativeSampledFringeArm

namespace DynApproxIdx.Main.NativeSampledFringeArm
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeSubstringArmExecution
open NativeSubstringCompression NativeNumericBatch NativeNumericFormation

def FrameSpec := ∀ (σ w N base top pc n : ℕ) (a : Invocation) (p : Planes) (perm temp : Cache)
    (log : List ℕ) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  let finish:=NativeExecuteJournaledArm.program a.job.mode
  let u:=run P ω c n
  8*(finish.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  Layout (cap σ) N base p → a.header+11 ≤ p.persistentSide → base ≤ top → top+log.length < cap σ →
  At P pc (program pc a.job.mode) → u.pc=NativePrepareSerializedSidePlan.endAt pc →
  (∀j<n,¬IsCompleted P (run P ω c j)) → (∀j≤n,usedCells (run P ω c j) ≤ usedCells c+↑n+↑(7*a.job.n)) →
  a.ready (cap σ) (TemporarySideJournal.observe u) →
  (u.mem 60).toNat=top+log.length → logAt top log (TemporarySideJournal.observe u).mem →
  cached u.mem p.persistentSide p.persistentFlag N perm → cached u.mem p.querySide p.queryFlag N temp →
  u.input=c.input → u.output=c.output →
  ∃ (k words : ℕ) (L : List ParseSymbol) (ghost : NatState),
    k≤n+(finish.emit.size+2)*(budget a.job.N a.job.n+23) ∧ words ≤ wordCharge a.job.N*a.job.n ∧
    let d:=run P ω c k
    d.pc=NativePrepareSerializedSidePlan.endAt pc+finish.emit.size ∧
    Matches ghost (view d) ∧ a.output (cap σ) words L ghost ∧ d.coinPos=u.coinPos ∧
    cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N temp ∧
    (d.mem 60).toNat=top+log.length ∧ logAt top log (TemporarySideJournal.observe d).mem ∧
    d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → (i < a.job.top ∨ a.job.top+words ≤ i) →
      (i < a.job.plan.dst ∨ a.job.last ≤ i) → (i < a.header+3 ∨ a.header+11 ≤ i) → d.mem i=u.mem i) ∧
    d.mem 23=u.mem 23 ∧ d.mem 63=u.mem 63 ∧
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,usedCells (run P ω c j) ≤ usedCells c+↑k+↑(7*a.job.n)


end DynApproxIdx.Main.NativeSampledFringeArm


