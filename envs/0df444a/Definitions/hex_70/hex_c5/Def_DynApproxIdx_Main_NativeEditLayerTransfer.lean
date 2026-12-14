-- Prove2me | Definitions.hex_70.hex_c5.Def_DynApproxIdx_Main_NativeEditLayerTransfer
-- name    : DynApproxIdx_Main_NativeEditLayerTransfer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:37:40.632818+00:00
-- url     : https://prove2.me/theorems/70c5be41-f35e-5325-9ba1-2af9693c9c07
-- title:
--   Physical transfer of replacement rows and sampled bits between parse levels
-- statement:
--   Assume the fixed-scale edit layer has valid bank and parent inputs and that the emitted windows meet the sampler and relay requirements, including separation of the new descriptors from cache, journal, width and relay writes. The installed RAM layer produces its directory update together with the next replacement buffer and bit plane in the same final configuration. The actual cursor and descriptor count identify the six-word records, and each emitted handle indexes its cached side bit. Execution time, coin use and space along the trace satisfy the edit-layer bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer

namespace DynApproxIdx.Main.NativeEditLayerTransfer
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativePermanentSideArguments NativeFinishEditPatch NativeExecuteEditLayer
open NativeNumericFormation NativeReplacementTree

/-- The emitted descriptors remain above the caches, below the journal and
outside the two three-word relay buffers and the width table. -/
structure Separation (N base : ℕ) (a : RowUpdate) (b : RelayData) (W : Workspace) : Prop where
  lower : base ≤ b.newSrc
  upper : b.newSrc + 6*b.newRows.length ≤ W.journal
  packets : W.packets+3*(b.oldIDs.length+b.newIDs.length) ≤ W.planes.persistentSide
  first : b.oldDst+3*b.oldRows.length ≤ b.newSrc
  second : b.newDst+3*b.newRows.length ≤ b.newSrc
  widths : DualPatchFringes.widths a.U+N ≤ b.newSrc

/-- The same RAM state carries both the serialized replacement rows and the
bits read by the next compiler. The side function comes from the actual
coin-cursor trace, including cache hits and repeated identifiers. -/
def Transfer {w : ℕ} (W : Workspace) (b : RelayData) (width : ℕ→ℕ)
    (trace : Final) (d : Config w) :=
  let rows:=namedRows b.newTable b.newRows
  let s:=TemporarySideJournal.observe d
  let side:=fun i=>(trace.cache i).getD false
  s.mem DirectoryParseRepair.arrayCell=b.newSrc ∧
  s.mem DirectoryParseRepair.lengthCell=rows.length ∧
  wordsAt s.mem b.newSrc (buffer width rows) ∧
  bitPlane W.side side s.mem rows ∧
  (∀i∈b.oldIDs++b.newIDs, ∃v, trace.cache i=some v ∧ d.mem (W.side+i)=word v)

def Spec := ∀ (σ w N base pc : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  BankReady σ p c → (∀u:Config w,BankFrame p c u → ParentReady σ p u) →
  (∀ (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol) (u v : Config w),
    let b:=p.relay so sn L' L''
    BankFrame p c u → Emitted p b wo wn root u v →
    so+6*b.oldRows.length=p.left.limit → sn+6*b.newRows.length=p.right.limit →
    (∃ n m,u=run P ω c n ∧ v=run P ω u m) →
    Separation N base (p.update wo wn) b W ∧
      FinishReady σ N base (p.update wo wn) b W cache ω v) →
  At P pc (NativeExecuteEditLayer.code pc p.op) → c.pc=pc →
  ∃ (cost wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol) (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    Outcome N pc p W cache P ω c cost wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
    let b:=p.relay so sn L' L''
    let trace:=visit W.planes NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache c.coinPos
    Transfer W b p.current.widths trace (run P ω c cost)
end DynApproxIdx.Main.NativeEditLayerTransfer


