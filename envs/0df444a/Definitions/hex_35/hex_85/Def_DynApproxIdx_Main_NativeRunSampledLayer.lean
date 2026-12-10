-- Prove2me | Definitions.hex_35.hex_85.Def_DynApproxIdx_Main_NativeRunSampledLayer
-- name    : DynApproxIdx_Main_NativeRunSampledLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:09:45.804285+00:00
-- url     : https://prove2.me/theorems/35858e14-6dd5-5c07-bab9-694589ca5acf
-- title:
--   Complete physical sampled substring half level
-- statement:
--   The physical word RAM splits the shared interior, emits the correct task descriptors, samples any newly encountered fringe symbols, and writes the next fringes. The output is the expected half-level view and the pass returns the exact cache and journal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_6d.hex_9d.Def_DynApproxIdx_Main_NativePrepareSampledLayer

namespace DynApproxIdx.Main.NativeRunSampledLayer
open DynBrooks RangeTree.RAM SignatureArena TemporarySideJournal NativeLazyParseSide NativeNumericFormation NativeAllQuerySides
open NativeFragmentSplit NativeFragmentEndpoint NativeSubstringLayerSplit NativeFringeLayerController NativeHalfFringeDispatch SubstringFringeView
open OrderedNameTable NativeHalfFringeViewAgreement NativeSubstringArmExecution

def code (pc : ℕ) : Program := NativePrepareSampledLayer.program.emit.code pc ++ NativeHalfFringeDispatch.code (NativePrepareSampledLayer.endAt pc)
def endAt (pc : ℕ) := NativeHalfFringeDispatch.endAt (NativePrepareSampledLayer.endAt pc)

def budget (j : Layer) := NativePrepareSampledLayer.budget j+2*(NativeFringeModeDispatch.load.emit.size+2)+3+bodyCost j.work j.next

def CoordFrame {w : ℕ} (j : Layer) (C : Context) (ω : ℕ→BitVec w) (coin : ℕ) :=
  let f:=(compiledView C j.work ω coin).1
  let tr:=visit C.planes C.perm ω (Work.req j.work) C.temp coin
  ∀i,i=j.out+1 ∨ i=j.out+2 →
    (i < f.job.top ∨ f.job.top+j.work.space ≤ i) ∧
    (i < f.job.plan.dst ∨ f.job.last ≤ i) ∧ (i < f.header+3 ∨ f.header+11 ≤ i) ∧
    (∀k∈(Work.req j.work),i≠f.job.plan.sideBase+k) ∧ (i < C.top ∨ C.top+tr.log.length ≤ i) ∧
    i∉tr.log ∧ (i < C.wb ∨ C.wb+f.vocab.length+Work.total j.work ≤ i)

def Ready {w : ℕ} (σ : ℕ) (j : Layer) (S : Finset ParseSymbol) (C : Context) (h : ℕ) (ω : ℕ→BitVec w) (s : Config w) :=
  NativePrepareSampledLayer.Ready σ j S C h s ∧
  8*(NativePrepareSampledLayer.program.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  j.work.matches j.jobs ∧ j.work.room (2^w) ∧ C.x=j.next.first ∧ C.y=j.next.stop ∧
  agreesWith C j.work S ω s.coinPos ∧ CoordFrame j C ω s.coinPos ∧ (∀x∈j.next.left++j.next.right,x.spell.length < cap σ) ∧
  ∀d:Config w,NativePrepareSampledLayer.SetUp j C s d → NativeHalfFringeDispatch.ready σ C j.work d

def Spec := ∀ (σ w pc : ℕ) (j : Layer) (S : Finset ParseSymbol) (C : Context) (h : ℕ) (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  Ready σ j S C h ω s → At P pc (code pc) → s.pc=pc →
  let v:=j.next
  let f := (compiledView C j.work ω s.coinPos).1
  let trace:=visit C.planes C.perm ω (Work.req j.work) C.temp s.coinPos
  ∃ (cost words : ℕ) (g : NatState) (L : List ParseSymbol) (t : Table) (left right : Slab),
    cost ≤ budget j ∧ words ≤ j.work.space ∧
    let d:=run P ω s cost
    d.pc=endAt pc ∧ Matches g (view d) ∧ Outputs f f.job.top words (cap σ) v g L t left right ∧
    NativePatchRelay.widthPlane C.wb g.mem L ∧ L.length ≤ f.vocab.length+(Work.total j.work) ∧
    v.fringe ≤ j.view.fringe+2 ∧ v.tokens (j.step.apply j.word)=j.step.apply (j.view.tokens j.word) ∧
    v.first ≤ v.stop ∧ v.stop ≤ (j.step.apply j.word).length ∧
    d.coinPos=trace.coins ∧ cached d.mem C.planes.persistentSide C.planes.persistentFlag C.N C.perm ∧
    cached d.mem C.planes.querySide C.planes.queryFlag C.N trace.cache ∧
    (d.mem 60).toNat=C.top+trace.log.length ∧ logAt C.top trace.log (TemporarySideJournal.observe d).mem ∧
    (d.mem (j.out+1)).toNat=v.first ∧ (d.mem (j.out+2)).toNat=v.stop ∧
    d.mem 23=s.mem 23 ∧ d.mem 63=s.mem 63 ∧ d.input=s.input ∧ d.output=s.output ∧
    (∀i,128 ≤ i → (i < j.q+10 ∨ j.q+19 ≤ i) → (i < j.out ∨ j.out+(j.jobs.words j.name).length ≤ i) →
      (i < f.job.top ∨ f.job.top+words ≤ i) → (i < f.job.plan.dst ∨ f.job.last ≤ i) → (i < f.header+3 ∨ f.header+11 ≤ i) →
      (∀k∈(Work.req j.work),i≠f.job.plan.sideBase+k) → (i < C.top ∨ C.top+trace.log.length ≤ i) →
      i∉trace.log → (i < C.wb ∨ C.wb+L.length ≤ i) → d.mem i=s.mem i) ∧
    (∀i<cost,¬IsCompleted P (run P ω s i)) ∧ ∀i≤cost,usedCells (run P ω s i) ≤ usedCells s+↑cost+↑(7*(Work.total j.work))
end DynApproxIdx.Main.NativeRunSampledLayer


