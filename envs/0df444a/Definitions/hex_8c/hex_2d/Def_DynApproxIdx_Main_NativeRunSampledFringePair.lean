-- Prove2me | Definitions.hex_8c.hex_2d.Def_DynApproxIdx_Main_NativeRunSampledFringePair
-- name    : DynApproxIdx_Main_NativeRunSampledFringePair
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:58:05.252402+00:00
-- url     : https://prove2.me/theorems/8c2d2058-3da2-51a7-84b9-441fb79b278f
-- title:
--   End-to-end randomized compression of two compact substring fringes
-- statement:
--   On every coin tape, the linked program prepares one shared partition for both serialized fringes and executes the two compression jobs with their common bounded scratch. Both semantic outputs, the final canonical vocabulary, and the exact query journal remain available. Time and peak memory are bounded by the compact requests and the checked interning charges.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Two-fringe substring recompression with shared random partitions.

import Definitions.hex_cb.hex_72.Def_DynApproxIdx_Main_NativeExecuteJournaledPair

namespace DynApproxIdx.Main.NativeRunSampledFringePair
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeSubstringCompression NativeNumericBatch NativeNumericFormation NumericParsePass
open NativeJointFringePartition NativePrepareBothFringeSides

def program (pc : ℕ) (mode : Pass) : Program :=
  NativePrepareBothFringeSides.code pc ++
    (NativeExecuteJournaledPair.program mode).emit.code (NativePrepareBothFringeSides.endAt pc)

def bound (a : Batch) :=
  cost a+((NativeExecuteJournaledPair.program a.left.job.mode).emit.size+2)*
    (budget a.N a.left.job.n+budget a.N a.right.job.n+48)

def Spec := ∀ (σ w N base top pc : ℕ) (a : Batch) (p : Planes) (perm temp : Cache)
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
    d.input=c.input ∧ d.output=c.output ∧ (∀j<cost,¬IsCompleted P (run P ω c j)) ∧
    ∀j≤cost,usedCells (run P ω c j) ≤ usedCells c+↑cost+↑(7*(a.left.job.n+a.right.job.n))
end DynApproxIdx.Main.NativeRunSampledFringePair


