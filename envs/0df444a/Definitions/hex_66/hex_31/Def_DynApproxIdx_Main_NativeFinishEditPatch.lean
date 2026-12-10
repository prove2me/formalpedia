-- Prove2me | Definitions.hex_66.hex_31.Def_DynApproxIdx_Main_NativeFinishEditPatch
-- name    : DynApproxIdx_Main_NativeFinishEditPatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:30:56.886939+00:00
-- url     : https://prove2.me/theorems/6631bd1a-7bf1-54db-9e18-1fe66d32832c
-- title:
--   Install an edit’s parent partition and commit the measured source row
-- statement:
--   The word RAM samples the canonical parent IDs, relays both compact windows, commits the current measured row and publishes the next patch controls. It preserves the exact permanent cache and coin cursor through the deterministic stages.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_de.hex_db.Def_DynApproxIdx_Main_NativePermanentPatchSidePair
import Definitions.hex_8f.hex_53.Def_DynApproxIdx_Main_NativeRelayCommitPatch

namespace DynApproxIdx.Main.NativeFinishEditPatch
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides FixedScaleController DirectoryParseRepair NativePatchWindowLoad
open NativePermanentSideArguments NativeMeasuredSplice MeasuredSequence NativeNumericFormation NativeReplacementTree SubstringFringeView
open NativePatchRelay NativeRelayLoadedPatch NativeRelayPatchPair NativeNumericBatch NativeInternedParsePass NumericParsePass OrderedNameTable

structure RowUpdate where
  mode : Pass
  arena : Arena
  pass : ℕ
  layers : ℕ
  table : ℕ
  top : ℕ
  U : ℕ
  source : ℕ
  row : PassRow
  original : Table
  cut : ℕ
  remove : ℕ
  widths : ℕ→ℕ
  sides : ℕ→Bool
  rows : List NativeReplacementTree.Row
  old : Finset ℕ

structure RelayData where
  oldSrc : ℕ
  oldDst : ℕ
  newSrc : ℕ
  newDst : ℕ
  widths : ℕ→ℕ
  table : Table
  oldRows : List Item
  newRows : List Item
  L : List ParseSymbol
  L' : List ParseSymbol
  L'' : List ParseSymbol
  symbols : List ParseSymbol
  more : List ParseSymbol
  rank : ℕ

def RelayData.oldIDs (b : RelayData) := (pack b.table b.oldRows).1
def RelayData.newTable (b : RelayData) := (pack b.table b.oldRows).2
def RelayData.newIDs (b : RelayData) := (pack b.newTable b.newRows).1

def RowUpdate.result (a : RowUpdate) := splice orderOps a.original a.cut a.remove (build a.widths a.sides a.rows)

def Safe (a : RowUpdate) (b : RelayData) (i : ℕ) :=
  128 ≤ i ∧ NativeRelayCommitPatch.keepFrom a.arena a.top a.layers ≤ i ∧ (i < b.oldDst ∨ b.oldDst+3*b.oldRows.length ≤ i) ∧
  (i < b.newDst ∨ b.newDst+3*b.newRows.length ≤ i) ∧ (∀j∈b.oldIDs,i≠DualPatchFringes.widths a.U+j) ∧
  (∀j∈b.newIDs,i≠DualPatchFringes.widths a.U+j)

def RelayReady (a : RowUpdate) (b : RelayData) (W : Workspace) (side : ℕ→Bool) (s : NatState) :=
  let R:=a.arena.R
  let width:=DualPatchFringes.widths a.U
  Ready R a.U b.oldSrc b.oldDst W.side .old b.widths side b.table b.oldRows b.L b.L' b.symbols s ∧
  Continue R a.U b.oldDst b.newSrc b.newDst W.side b.widths side b.table b.oldRows b.newRows b.L' b.L'' b.more s ∧
  NativeRelayCommitPatch.keepFrom a.arena a.top a.layers ≤ b.oldDst ∧ NativeRelayCommitPatch.keepFrom a.arena a.top a.layers ≤ b.newDst ∧
  NativeRelayCommitPatch.keepFrom a.arena a.top a.layers ≤ width ∧
  ∀u:NatState,wordsAt u.mem b.oldDst (source (spelling b.L') side b.oldIDs) →
    wordsAt u.mem b.newDst (source (spelling b.L'') side b.newIDs) → widthPlane width u.mem b.L'' →
    (∀j,j∉NativeRelayLoadedPatch.changed → (j < b.oldDst ∨ b.oldDst+3*b.oldRows.length ≤ j) →
      (j < b.newDst ∨ b.newDst+3*b.newRows.length ≤ j) → (∀id∈b.oldIDs,j≠width+id) → (∀id∈b.newIDs,j≠width+id) → u.mem j=s.mem j) →
    NativeRelayCommitPatch.PrepareCommit a.mode a.arena a.pass a.layers a.table a.top a.U a.source a.row a.original a.cut a.remove a.widths a.sides a.rows
      a.old b.rank b.oldRows.length b.newSrc b.newRows.length u

def relayAt (pc : ℕ) := NativePermanentPatchSidePair.endAt pc
def endAt (pc : ℕ) (mode : Pass) := relayAt pc+(NativeRelayCommitPatch.program mode).emit.size
def code (pc : ℕ) (mode : Pass) : Program := NativePermanentPatchSidePair.code pc ++ (NativeRelayCommitPatch.program mode).emit.code (relayAt pc)
def budget (a : RowUpdate) (b : RelayData) :=
  NativePermanentPatchSides.budget .old b.oldIDs.length+NativePermanentPatchSides.budget .new b.newIDs.length+
    ((NativeRelayCommitPatch.program a.mode).emit.size+2)*(10*(b.oldRows.length+b.newRows.length)+20+190000*(3*a.layers+4)^4)

def Spec := ∀ (σ w N base pc : ℕ) (a : RowUpdate) (b : RelayData) (W : Workspace) (cache : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  let p:=W.planes
  let trace:=visit p NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache c.coinPos
  let side:=fun i=>(trace.cache i).getD false
  a.arena.R=cap σ → NativePermanentPatchSides.Ready σ N base a.U b.oldSrc .old b.oldIDs W cache c →
  NativePermanentPatchSidePair.ReadyAfterOld σ N base a.U b.newSrc b.oldIDs b.newIDs W cache ω c → (∀i∈(b.oldIDs++b.newIDs),i<N) →
  (∀i,i<N → Safe a b (p.querySide+i) ∧ Safe a b (p.queryFlag+i)) →
  8*((NativeRelayCommitPatch.program a.mode).degree+1)*Nat.clog 2 (σ+3) ≤ w →
  (∀u:Config w,u.coinPos=trace.coins → cached u.mem p.querySide p.queryFlag N trace.cache →
    (∀i,128 ≤ i → NativePermanentPatchSidePair.Protected W (b.oldIDs++b.newIDs) trace.log i → u.mem i=c.mem i) →
    RelayReady a b W side (TemporarySideJournal.observe u)) →
  At P pc (code pc a.mode) → c.pc=pc →
  ∃ (cost words : ℕ) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    cost ≤ budget a b ∧ words ≤ NativeRelayCommitPatch.charge a.layers ∧
    let d:=run P ω c cost
    d.pc=endAt pc a.mode ∧ d.coinPos=trace.coins ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
    DirectoryParseRepair.Output a.mode a.arena a.pass a.layers a.table a.top words a.row a.result a.old done beforeCommit commitOut ∧
    Matches start (view d) ∧ start.mem passCell=a.pass+1 ∧ start.mem (header+8)=a.top+words ∧ start.mem (header+4)=a.table ∧ start.mem (header+5)=a.layers ∧
    start.mem cutCell=b.rank ∧ start.mem removeCell=b.oldRows.length ∧ start.mem arrayCell=b.newSrc ∧ start.mem lengthCell=b.newRows.length ∧
    (∀i,i≠cutCell → i≠removeCell → i≠arrayCell → i≠lengthCell → start.mem i=commitOut.mem i) ∧
    (∀l r,l<a.layers → rowAt commitOut.mem a.table l r → rowAt start.mem a.table l r) ∧
    wordsAt start.mem b.oldDst (source (spelling b.L') side b.oldIDs) ∧ wordsAt start.mem b.newDst (source (spelling b.L'') side b.newIDs) ∧
    widthPlane (DualPatchFringes.widths a.U) start.mem b.L'' ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,
      usedCells (run P ω c i) ≤ usedCells c+↑cost+↑(7*(b.oldIDs.length+b.newIDs.length))
end DynApproxIdx.Main.NativeFinishEditPatch


