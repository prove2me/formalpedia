-- Prove2me | Definitions.hex_41.hex_bc.Def_DynApproxIdx_Main_NativeHalfFringeDispatch
-- name    : DynApproxIdx_Main_NativeHalfFringeDispatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:03:47.224166+00:00
-- url     : https://prove2.me/theorems/41bc5107-bfb7-5618-abd0-6e76aa83f3f9
-- title:
--   Measured conditional sampled-fringe program
-- statement:
--   A linked word RAM reads the serialized job count and executes the corresponding sampled fringe program. Both paths use the shared cache and terminate at the same program point with exact widths, journal and stepwise bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native sampled substring layer controller.

import Definitions.hex_37.hex_c5.Def_DynApproxIdx_Main_NativeRefreshSampledSolo
import Definitions.hex_a5.hex_9d.Def_DynApproxIdx_Main_NativeFringeModeDispatch

namespace DynApproxIdx.Main.NativeHalfFringeDispatch
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeSubstringCompression NativeNumericFormation NativeNumericBatch
open NativeFringeLayerController NativeRealizeArmPartition NativeJointFringePartition SubstringFringeView OrderedNameTable

def oneAt (pc : ℕ) := pc+NativeFringeModeDispatch.load.emit.size+3
def oneEnd (pc : ℕ) := NativeRefreshSampledSolo.refreshAt (oneAt pc) .pairs+NativeRefreshJournaledFringes.program.emit.size
def bothAt (pc : ℕ) := oneEnd pc+1
def endAt (pc : ℕ) := NativeRefreshSampledPair.refreshAt (bothAt pc) .pairs+NativeRefreshJournaledFringes.program.emit.size

def code (pc : ℕ) : Program :=
  NativeFringeModeDispatch.code pc (bothAt pc) ++
    (NativeRefreshSampledSolo.program (oneAt pc) .pairs ++
      ([(Instr.jmp (endAt pc))] ++ NativeRefreshSampledPair.program (bothAt pc) .pairs))

structure Context where
  N : ℕ
  base : ℕ
  top : ℕ
  wb : ℕ
  out : ℕ
  x : ℕ
  y : ℕ
  planes : Planes
  perm : Cache
  temp : Cache

def Work.tag : Work→ℕ | .one _=>1 | .two _=>2
def Work.req : Work→List ℕ | .one a=>ids a | .two b=>ids b.left++ids b.right
def Work.total : Work→ℕ | .one a=>a.job.n | .two b=>b.n
def compiledView {w : ℕ} (C : Context) (work : Work) (ω : ℕ→BitVec w) (coin : ℕ) : Invocation×View :=
  match work with
  | .one a=>let b:=chosenArm a C.planes C.perm C.temp ω coin; (b,⟨b.target,0,0,[]⟩)
  | .two a=>let b:=Joint a C.planes C.perm C.temp ω coin; (b.left,⟨b.left.target,C.x,C.y,b.right.target⟩)

def bodyCost (work : Work) (v : View) :=
  (match work with
    | .one a=>NativeRunSampledFringe.bound a+3*(onlyLeft.emit.size+2)+1
    | .two b=>NativeRunSampledFringePair.bound b)+
  (NativeRefreshJournaledFringes.program.emit.size+2)*(3*v.fringe+9)

def bodyArgs {w : ℕ} (σ : ℕ) (C : Context) (work : Work) (c : Config w) :=
  match work with
  | .one a=>NativeRunSampledFringe.Args σ w C.N C.base C.top a C.planes C.perm C.temp c
  | .two b=>NativePrepareBothFringeSides.Args σ w C.N C.base C.top b C.planes C.perm C.temp c

def ready {w : ℕ} (σ : ℕ) (C : Context) (work : Work) (c : Config w) :=
  let f:=work.first
  f.job.mode=Pass.pairs ∧
  2<w ∧ 8*(NativeFringeModeDispatch.load.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*((NativeExecuteJournaledArm.program .pairs).degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*((NativeExecuteJournaledPair.program .pairs).degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(onlyLeft.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeRefreshJournaledFringes.program.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  128 ≤ C.out ∧ C.out+19 < cap σ ∧ (c.mem 20).toNat=C.out ∧ (c.mem C.out).toNat=(Work.tag work) ∧
  f.header+11 ≤ C.planes.persistentSide ∧ f.header+11 < cap σ ∧
  128 ≤ C.wb ∧ f.job.top+work.space ≤ C.wb ∧ C.wb+f.vocab.length+(Work.total work) ≤ f.job.plan.sideBase ∧
  (c.mem f.header).toNat=C.wb ∧ NativePatchRelay.widthPlane C.wb (observe c).mem f.vocab ∧
  ∀d:Config w,(d.mem 62).toNat=C.out+3 → (∀i,Outside 64 i → i∉NativeFringeModeDispatch.changed → d.mem i=c.mem i) →
    bodyArgs σ C work d

def Spec := ∀ (σ w pc : ℕ) (C : Context) (work : Work) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  ready σ C work c → At P pc (code pc) → c.pc=pc →
  let (f,v):=compiledView C work ω c.coinPos
  let trace:=visit C.planes C.perm ω (Work.req work) C.temp c.coinPos
  (∀x∈v.left++v.right,x.spell.length < cap σ) →
  ∃ (cost words : ℕ) (g : NatState) (L : List ParseSymbol) (t : Table) (left right : Slab),
    cost ≤ 2*(NativeFringeModeDispatch.load.emit.size+2)+3+bodyCost work v ∧ words ≤ work.space ∧
    let d:=run P ω c cost
    d.pc=endAt pc ∧ Matches g (view d) ∧ Outputs f f.job.top words (cap σ) v g L t left right ∧
    NativePatchRelay.widthPlane C.wb g.mem L ∧ L.length ≤ f.vocab.length+(Work.total work) ∧
    d.coinPos=trace.coins ∧ cached d.mem C.planes.persistentSide C.planes.persistentFlag C.N C.perm ∧
    cached d.mem C.planes.querySide C.planes.queryFlag C.N trace.cache ∧
    (d.mem 60).toNat=C.top+trace.log.length ∧ logAt C.top trace.log (observe d).mem ∧
    d.mem 23=c.mem 23 ∧ d.mem 63=c.mem 63 ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → (i < f.job.top ∨ f.job.top+words ≤ i) →
      (i < f.job.plan.dst ∨ f.job.last ≤ i) → (i < f.header+3 ∨ f.header+11 ≤ i) →
      (∀j∈(Work.req work),i≠f.job.plan.sideBase+j) → (i < C.top ∨ C.top+trace.log.length ≤ i) →
      i∉trace.log → (i < C.wb ∨ C.wb+L.length ≤ i) → d.mem i=c.mem i) ∧
    (∀j<cost,¬IsCompleted P (run P ω c j)) ∧ ∀j≤cost,usedCells (run P ω c j) ≤ usedCells c+↑cost+↑(7*(Work.total work))
end DynApproxIdx.Main.NativeHalfFringeDispatch


