-- Prove2me | Definitions.hex_35.hex_47.Def_DynApproxIdx_Main_NativeClippedInterval
-- name    : DynApproxIdx_Main_NativeClippedInterval
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T12:11:06.961987+00:00
-- url     : https://prove2.me/theorems/3547541a-28e6-5c63-b982-4bea30914cad
-- title:
--   Clipped row-tree interval query on a common parse directory
-- statement:
--   For the pattern level chosen by the signature split procedure, let a stored balanced run tree represent the corresponding level of a clipped substring. Given the global seed and split tables and the shared parse directory, one word-RAM call returns one exactly when the interval contains a Hamming or edit occurrence. It enumerates the clipped anchors, searches the seeds and tests the residual candidates. Scratch space is reused and the source directory is preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, indexed bisection predicates for approximate occurrence reporting.

import Definitions.hex_03.hex_36.Def_DynApproxIdx_Main_NativeAnchorEdgeBands
import Definitions.hex_48.hex_71.Def_DynApproxIdx_Main_NativeIntervalLookup
namespace DynApproxIdx.Main.NativeClippedInterval
open RangeTree.RAM NativeApproximateStart NativeIntervalLookup NativeLiteralSliceEqual NativeApproximatePath
open RangeTree.RAM.Expr (reg)
def preserve := stores [(60,reg 31),(61,reg 50),(62,reg 51)]
def loadTree := cmds [.set 31 (get 45),.set 32 (get 54),.set 33 (get 55),.set 34 (get 56),.set 35 (get 57)]
def finish := cmds [put 46 (reg 31-get 45),.set 31 (get 60),.set 50 (get 61),.set 51 (get 62)]
def setup := Cmd.seq preserve loadTree
def program := Cmd.seq setup (.seq NativeAnchorEdgeBands.collect (.seq finish NativeIntervalLookup.program))
structure Job where
  query : Query
  tree : IndexedAnchorRows.RowSeq
  word : List ParseSymbol
  root : ℕ
  depth : ℕ
  reach : ℕ
  alpha : ℕ
def Job.base (j : Job) := j.query.catalog.edgeBase
def Job.reserve (j : Job) := NativeAnchorEdgeBands.capacity j.depth j.reach j.alpha
def Job.ticks (j : Job) := 12+NativeAnchorEdgeBands.cost j.depth j.reach j.alpha (2*IndexedAnchorRows.height j.tree)+j.query.work
def Job.entries (j : Job) := fields j.query.catalog j.query.k j.query.P.length j.query.T.length
def Job.params (j : Job) := [j.root,j.alpha,j.depth+j.reach,IndexedAnchorRows.counted j.tree]
structure Bounds (j : Job) (R : ℕ) : Prop where
  valid : j.query.valid R
  ceiling : j.query.q+63<R
  buffer : j.base+j.reserve ≤ j.query.q
  cutEnd : j.query.catalog.cutBase+j.query.catalog.cuts.length ≤ j.base
  seedEnd : j.query.catalog.seedBase+j.query.catalog.seeds.size ≤ j.base
  root : j.root<R
  alpha : j.alpha<R
  radius : j.depth+j.reach<R
  count : IndexedAnchorRows.counted j.tree<R
  sound : MeasuredSequence.Sound IndexedAnchorRows.operations j.tree
  source : MeasuredSequence.flatten j.tree=(parseRuns j.word).map IndexedAnchorRows.packed
  edges : j.query.catalog.edges=ClippedAnchor.centers j.word j.depth j.alpha j.reach
structure Input (j : Job) (R : ℕ) (s : NatState) : Prop where
  rootTree : NativeAnchorEdgeBands.RowHeap R j.base j.root s j.tree
  directory : Directory R j.base j.query.ta j.query.tb j.query.name j.query.inv s.mem j.query.da j.query.db
    (j.query.P.map ParseSymbol.letter) (j.query.T.map ParseSymbol.letter) j.query.rows
  anchor : Anchor s j.query.da j.query.db j.query.q j.query.ta j.query.tb j.query.rows.length j.query.edit
  lower : s.mem 50=j.query.lo
  upper : s.mem 51=j.query.hi
  config : ∀i (h:i<j.entries.length),i≠6 → s.mem (j.query.q+40+i)=j.entries[i]
  treeParams : arrayAt (j.query.q+54) j.params s.mem
  cuts : arrayAt j.query.catalog.cutBase j.query.catalog.cuts s.mem
  seeds : NativeSeedProbe.stored j.query.catalog.seedBase j.query.catalog.seeds s.mem
def untouched (j : Job) (x : ℕ) := x∉NativeIntervalLookup.scratch ∧ x∉NativeAnchorEdgeBands.outerRegs ∧ x∉([31,32,33,34,35,50,51]:List ℕ).toFinset ∧
  (x<j.base ∨ j.base+j.reserve ≤ x) ∧ NativeIntervalLookup.outside j.query.q x ∧ x≠j.query.q+46 ∧ (x<j.query.q+60 ∨ j.query.q+63 ≤ x)
def Spec : Prop := ∀ (σ : ℕ) (j : Job) (s : NatState),Bounds j (cap σ) → Input j (cap σ) s →
  ∃ k t,k ≤ j.ticks ∧ BEval (cap σ) program s k t ∧ t.mem 22=(if j.query.answer then 1 else 0) ∧
    Context j.query (cap σ) t ∧ t.input=s.input ∧ t.output=s.output ∧ (∀x,untouched j x → t.mem x=s.mem x)
open AnchorRect ReportingIntervals IndexedFragmentKeys NamedFragmentLCE PMEdits.Main
def MachineResult {w : ℕ} (j : Job) (P : DynBrooks.Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : DynBrooks.Config w) (yes : Bool) : Prop :=
  ∃ k,k ≤ (program.emit.size+2)*j.ticks ∧ let t:=DynBrooks.run P ω c k
    t.pc=pc+program.emit.size ∧ (t.mem 22).toNat=(if yes then 1 else 0) ∧ t.input=c.input ∧ t.output=c.output ∧
    (∀x,Outside 64 x → untouched j x → t.mem x=c.mem x) ∧ (∀i<k,¬DynBrooks.IsCompleted P (DynBrooks.run P ω c i)) ∧
    ∀i ≤ k,(DynBrooks.run P ω c i).coinPos=c.coinPos ∧ usedCells (DynBrooks.run P ω c i) ≤ usedCells c+i
def IndexedSpec : Prop := ∀ (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ→List ParseSymbol),0<k → k<P.length → CompressionPath layer 0 ops → layer 0=P.map ParseSymbol.letter →
    (layer ops.length).length ≤ 1 → ∀ w,6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w → ∀ (ω : ℕ→BitVec w) (κ : QKind),
    let capP:=5*k*(max 1 ops.length)
    let beta:=(capP+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=capP*(2*ops.length+1)+2*beta
    ∃ steps qs slots v,PatternRun P k ops layer alpha ω steps qs slots v ∧
      ∀ (j : Job) (TL localLayer : ℕ→List ParseSymbol) (names : List ParseSymbol),
        let a:=j.query
        a.P=P → a.k=k → a.kind=κ → j.depth=v → j.alpha=alpha → j.reach=reach →
        CompressionPath TL 0 ops → TL 0=a.T.map ParseSymbol.letter → (TL ops.length).length ≤ 1 →
        (∀x∈symbols (build (P.map ParseSymbol.letter) ops),x∈names) → (∀x∈symbols (build (a.T.map ParseSymbol.letter) ops),x∈names) →
        a.catalog.seeds=seedArray (AnchorRect.trace κ k v P a.T (layer v) (TL v) alpha reach) → a.catalog.cuts=splitWords (layer v) alpha →
        a.lo ≤ a.hi → a.hi ≤ a.T.length → CompressionPath localLayer 0 ops →
        localLayer 0=(frag a.T a.lo (min a.T.length (a.hi+(P.length-k)))).map ParseSymbol.letter → (localLayer ops.length).length ≤ 1 → j.word=localLayer v →
        ∀ (σ : ℕ) (s : NatState),Bounds j (cap σ) → Input j (cap σ) s → 8*(program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
        ∀ (machine : DynBrooks.Program) pc (c : DynBrooks.Config w),c.pc=pc → At machine pc (program.emit.code pc) → Matches s (view c) →
          ∃ yes,(yes=true ↔ ∃ x∈queryPositions k P a.T κ,a.lo ≤ x ∧ x ≤ a.hi) ∧ MachineResult j machine ω pc c yes
end DynApproxIdx.Main.NativeClippedInterval


