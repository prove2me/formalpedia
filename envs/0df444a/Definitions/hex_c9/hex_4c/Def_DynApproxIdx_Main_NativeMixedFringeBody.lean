-- Prove2me | Definitions.hex_c9.hex_4c.Def_DynApproxIdx_Main_NativeMixedFringeBody
-- name    : DynApproxIdx_Main_NativeMixedFringeBody
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:16:00.369125+00:00
-- url     : https://prove2.me/theorems/c94c6ada-10a4-54d2-9f4c-b137251d01bc
-- title:
--   Common result of deterministic and sampled fringe levels
-- statement:
--   Both modes emit the next measured fringe view, preserve the correct journal, and reach the directory advance label. The run path preserves the coin count and the half path reports the exact append-only journal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_92.hex_f9.Def_DynApproxIdx_Main_NativeMixedFringeDirectory

namespace DynApproxIdx.Main.NativeMixedFringeBody
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides NativeNumericFormation
open NativeFringeLayerController NativeHalfFringeDispatch SubstringFringeView NativeSubstringArmExecution

def invocation {w : ℕ} (a : NativeFringePhaseRow.Row) (j : Layer) (C : Context) (ω : ℕ→BitVec w) (coin : ℕ) : Invocation :=
  match a.directory.mode with
  | .runs => j.work.first
  | .pairs => (compiledView C j.work ω coin).1

def allowance (a : NativeFringePhaseRow.Row) (j : Layer) :=
  match a.directory.mode with
  | .runs => 0
  | .pairs => 7*Work.total j.work

def budget (a : NativeFringePhaseRow.Row) (j : Layer) :=
  match a.directory.mode with
  | .runs => NativeWordRunFringeLayer.budget j+1
  | .pairs => NativeRunSampledLayer.budget j

def Ready {w : ℕ} (σ : ℕ) (a : NativeFringePhaseRow.Row) (j : Layer) (C : Context) (h : ℕ) (S : Finset ParseSymbol)
    (ω : ℕ→BitVec w) (s : Config w) :=
  match a.directory.mode with
  | .runs => NativeRunJournaledLayer.Ready (cap σ) C.wb j (observe s) ∧
      8*(NativeRunJournaledLayer.program.degree+1)*Nat.clog 2 (σ+3) ≤ w
  | .pairs => NativeRunSampledLayer.Ready σ j S C h ω s

def journal {w : ℕ} (a : NativeFringePhaseRow.Row) (j : Layer) (C : Context) (ω : ℕ→BitVec w) (s d : Config w) :=
  match a.directory.mode with
  | .runs => d.coinPos=s.coinPos ∧ d.mem 60=s.mem 60
  | .pairs =>
    let t:=visit C.planes C.perm ω (Work.req j.work) C.temp s.coinPos
    d.coinPos=t.coins ∧ (d.mem 60).toNat=C.top+t.log.length ∧ logAt C.top t.log (observe d).mem ∧
    cached d.mem C.planes.persistentSide C.planes.persistentFlag C.N C.perm ∧
    cached d.mem C.planes.querySide C.planes.queryFlag C.N t.cache

def otherFrame {w : ℕ} (a : NativeFringePhaseRow.Row) (j : Layer) (C : Context) (ω : ℕ→BitVec w) (s : Config w) (i : ℕ) :=
  let f:=invocation a j C ω s.coinPos
  match a.directory.mode with
  | .runs => i≠NativeRunJournaledLayer.slot f.header
  | .pairs =>
    let t:=visit C.planes C.perm ω (Work.req j.work) C.temp s.coinPos
    (∀k∈(Work.req j.work),i≠f.job.plan.sideBase+k) ∧ (i < C.top ∨ C.top+t.log.length ≤ i) ∧ i∉t.log

def Frame {w : ℕ} (a : NativeFringePhaseRow.Row) (j : Layer) (C : Context) (ω : ℕ→BitVec w) (s d : Config w) (words vocabSize : ℕ) :=
  let f:=invocation a j C ω s.coinPos
  ∀i,128 ≤ i → (i < j.q+10 ∨ j.q+19 ≤ i) → (i < j.out ∨ j.out+19 ≤ i) →
    (i < f.job.top ∨ f.job.top+words ≤ i) → (i < f.job.plan.dst ∨ f.job.last ≤ i) → (i < f.header+3 ∨ f.header+11 ≤ i) →
    (i < C.wb ∨ C.wb+vocabSize ≤ i) → otherFrame a j C ω s i → d.mem i=s.mem i

def Result {w : ℕ} (σ : ℕ) (a : NativeFringePhaseRow.Row) (j : Layer) (C : Context) (ω : ℕ→BitVec w) (s d : Config w)
    (words : ℕ) (z : NatState) (L : List ParseSymbol) (t : OrderedNameTable.Table) (left right : Slab) :=
  let f:=invocation a j C ω s.coinPos
  let v:=j.next
  words ≤ j.work.space ∧ Outputs f f.job.top words (cap σ) v z L t left right ∧
  NativePatchRelay.widthPlane C.wb z.mem L ∧ L.length ≤ f.vocab.length+Work.total j.work ∧
  (∀i,128 ≤ i → (d.mem i).toNat=z.mem i) ∧ (d.mem (j.out+1)).toNat=v.first ∧ (d.mem (j.out+2)).toNat=v.stop ∧
  v.tokens (j.step.apply j.word)=j.step.apply (j.view.tokens j.word) ∧ v.fringe ≤ j.view.fringe+2 ∧
  v.first ≤ v.stop ∧ v.stop ≤ (j.step.apply j.word).length ∧
  d.mem 23=s.mem 23 ∧ d.mem 63=s.mem 63 ∧ d.input=s.input ∧ d.output=s.output ∧
  journal a j C ω s d ∧ Frame a j C ω s d words L.length

def Spec := ∀ (σ w pc : ℕ) (a : NativeFringePhaseRow.Row) (j : Layer) (C : Context) (h : ℕ) (S : Finset ParseSymbol)
    (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  Ready σ a j C h S ω s → At P pc (NativeMixedFringeDirectory.code pc) →
  s.pc=NativeWordFringePhaseSelect.destination a.directory.mode (NativeMixedFringeDirectory.halfAt pc) (NativeMixedFringeDirectory.runAt pc) →
  ∃ (cost words : ℕ) (z : NatState) (L : List ParseSymbol) (t : OrderedNameTable.Table) (left right : Slab),
    cost ≤ budget a j ∧ let d:=run P ω s cost
    d.pc=NativeMixedFringeDirectory.advanceAt pc ∧ Result σ a j C ω s d words z L t left right ∧
    (∀i < cost,¬IsCompleted P (run P ω s i)) ∧ ∀i ≤ cost,usedCells (run P ω s i) ≤ usedCells s+↑cost+↑(allowance a j)
end DynApproxIdx.Main.NativeMixedFringeBody


