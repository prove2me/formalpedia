-- Prove2me | Definitions.hex_de.hex_db.Def_DynApproxIdx_Main_NativePermanentPatchSidePair
-- name    : DynApproxIdx_Main_NativePermanentPatchSidePair
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:29:46.515149+00:00
-- url     : https://prove2.me/theorems/dedbdec8-6fcc-58cc-8ec1-95a748d2ac82
-- title:
--   Permanent side sampling over two emitted edit windows
-- statement:
--   The old and new emitted parent identifiers are processed in physical order. The final cache and tape cursor equal the visit on their concatenation, including cached choices for every requested ID.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_d6.hex_70.Def_DynApproxIdx_Main_NativePermanentPatchSides

namespace DynApproxIdx.Main.NativePermanentPatchSidePair
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativePermanentSideArguments NativePatchWindowLoad

def newAt (pc : ℕ) := NativePermanentPatchSides.endAt pc .old
def endAt (pc : ℕ) := NativePermanentPatchSides.endAt (newAt pc) .new
def code (pc : ℕ) : Program := NativePermanentPatchSides.code pc .old ++ NativePermanentPatchSides.code (newAt pc) .new

def Protected (W : Workspace) (ids : List ℕ) (log : List ℕ) (i : ℕ) :=
  (i < W.packets ∨ W.packets+3*ids.length ≤ i) ∧ (∀j∈ids,i≠W.work+j) ∧
  (i < W.journal ∨ W.journal+log.length ≤ i) ∧ i∉log

def ReadyAfterOld {w : ℕ} (σ N base U src : ℕ) (old fresh : List ℕ) (W : Workspace) (cache : Cache)
    (ω : ℕ→BitVec w) (c : Config w) :=
  let trace:=visit W.planes NativePermanentSidePackets.emptyCache ω old cache c.coinPos
  ∀d:Config w,d.coinPos=trace.coins → cached d.mem W.planes.querySide W.planes.queryFlag N trace.cache →
    cached d.mem W.planes.persistentSide W.planes.persistentFlag N NativePermanentSidePackets.emptyCache →
    (∀i,128 ≤ i → Protected W old trace.log i → d.mem i=c.mem i) →
    NativePermanentPatchSides.Ready σ N base U src .new fresh W trace.cache d

def Spec := ∀ (σ w N base U srcOld srcNew pc : ℕ) (old fresh : List ℕ) (W : Workspace) (cache : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  NativePermanentPatchSides.Ready σ N base U srcOld .old old W cache c → ReadyAfterOld σ N base U srcNew old fresh W cache ω c →
  (∀i∈(old++fresh),i<N) → At P pc (code pc) → c.pc=pc →
  let p:=W.planes
  let trace:=visit p NativePermanentSidePackets.emptyCache ω (old++fresh) cache c.coinPos
  ∃ k,k ≤ NativePermanentPatchSides.budget .old old.length+NativePermanentPatchSides.budget .new fresh.length ∧ let d:=run P ω c k
    d.pc=endAt pc ∧ d.coinPos=trace.coins ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
    cached d.mem p.persistentSide p.persistentFlag N NativePermanentSidePackets.emptyCache ∧
    (∀i∈(old++fresh),∃b,trace.cache i=some b ∧ d.mem (p.querySide+i)=word b) ∧
    d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → Protected W (old++fresh) trace.log i → d.mem i=c.mem i) ∧
    (∀i < k,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ k,usedCells (run P ω c i) ≤ usedCells c+↑k+↑(7*(old.length+fresh.length))
end DynApproxIdx.Main.NativePermanentPatchSidePair


