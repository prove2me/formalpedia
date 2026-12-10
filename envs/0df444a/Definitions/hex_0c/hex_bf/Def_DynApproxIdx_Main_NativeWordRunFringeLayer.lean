-- Prove2me | Definitions.hex_0c.hex_bf.Def_DynApproxIdx_Main_NativeWordRunFringeLayer
-- name    : DynApproxIdx_Main_NativeWordRunFringeLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:12:44.064583+00:00
-- url     : https://prove2.me/theorems/0cbf153a-8ac0-57a8-83d7-9870a4003ac1
-- title:
--   Physical run-compression level with journal preservation
-- statement:
--   The native run level computes the next substring view and its measured fringes with all width and coordinate invariants. It preserves the exact coin position and the query journal cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_32.hex_21.Def_DynApproxIdx_Main_NativeRunJournaledLayer

namespace DynApproxIdx.Main.NativeWordRunFringeLayer
open DynBrooks RangeTree.RAM TemporarySideJournal NativeFringeLayerController NativeFragmentEndpoint SubstringFringeView

def budget (j : Layer) := (NativeRunJournaledLayer.program.emit.size+2)*(192*(NativeFragmentEndpoint.depth j.tree+1)+80+j.work.ticks+3*j.next.fringe)

def Spec := ∀ (σ w wb pc : ℕ) (j : Layer) (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  NativeRunJournaledLayer.Ready (cap σ) wb j (observe s) →
  8*(NativeRunJournaledLayer.program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  At P pc (NativeRunJournaledLayer.program.emit.code pc) → s.pc=pc →
  ∃ (cost words : ℕ) (z : NatState) (L : List ParseSymbol) (t : OrderedNameTable.Table) (left right : Slab),
    let v:=j.next
    let f:=j.work.first
    let d:=run P ω s cost
    cost ≤ budget j ∧ words ≤ j.work.space ∧ d.pc=pc+NativeRunJournaledLayer.program.emit.size ∧
    Outputs f f.job.top words (cap σ) v z L t left right ∧ NativePatchRelay.widthPlane wb z.mem L ∧ L.length ≤ NativeFringeLayerWidthStep.high j ∧
    (∀i,Outside 64 i → i≠60 → (d.mem i).toNat=z.mem i) ∧
    (d.mem (j.out+1)).toNat=v.first ∧ (d.mem (j.out+2)).toNat=v.stop ∧
    v.tokens (j.step.apply j.word)=j.step.apply (j.view.tokens j.word) ∧ v.fringe ≤ j.view.fringe+2 ∧
    v.first ≤ v.stop ∧ v.stop ≤ (j.step.apply j.word).length ∧
    d.mem 60=s.mem 60 ∧ d.mem 23=s.mem 23 ∧ d.mem 63=s.mem 63 ∧ d.input=s.input ∧ d.output=s.output ∧
    (∀i,128 ≤ i → i≠NativeRunJournaledLayer.slot f.header →
      (i < j.q+10 ∨ j.q+19 ≤ i) → (i < j.out ∨ j.out+19 ≤ i) →
      (i < f.job.top ∨ f.job.top+words ≤ i) → (i < f.job.plan.dst ∨ f.job.last ≤ i) → (i < f.header+3 ∨ f.header+11 ≤ i) →
      (i < wb ∨ wb+L.length ≤ i) → d.mem i=s.mem i) ∧
    (∀i < cost,¬IsCompleted P (run P ω s i)) ∧ ∀i ≤ cost,
      (run P ω s i).coinPos=s.coinPos ∧ usedCells (run P ω s i) ≤ usedCells s+↑cost
end DynApproxIdx.Main.NativeWordRunFringeLayer


