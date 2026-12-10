-- Prove2me | Definitions.hex_12.hex_51.Def_DynApproxIdx_Main_NativeSampledFringeArm
-- name    : DynApproxIdx_Main_NativeSampledFringeArm
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:47:28.670304+00:00
-- url     : https://prove2.me/theorems/125178be-69d1-59e3-927d-1e663f8a606f
-- title:
--   Continue into native compression after a journaled side scan
-- statement:
--   The compiled compression segment starts exactly where the compact partition scan returns. It preserves the sampled caches, journal and coin cursor and retains the exact compressed output and vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Shared-vocabulary substring recompression on a word RAM.

import Definitions.hex_3b.hex_71.Def_DynApproxIdx_Main_NativeExecuteJournaledArm

namespace DynApproxIdx.Main.NativeSampledFringeArm
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeSubstringArmExecution
open NativeSubstringCompression NativeNumericBatch NativeNumericFormation

def program (pc : ℕ) (mode : Pass) : Program :=
  NativePrepareSerializedSidePlan.code pc ++
    (NativeExecuteJournaledArm.program mode).emit.code (NativePrepareSerializedSidePlan.endAt pc)

/-- Execute the native compression at the continuation of an already checked
random-side preparation, keeping both cache planes and their journal. -/
def Spec := ∀ (σ w N base top pc n : ℕ) (a : Invocation) (p : Planes) (perm temp : Cache)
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
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,usedCells (run P ω c j) ≤ usedCells c+↑k+↑(7*a.job.n)

end DynApproxIdx.Main.NativeSampledFringeArm


