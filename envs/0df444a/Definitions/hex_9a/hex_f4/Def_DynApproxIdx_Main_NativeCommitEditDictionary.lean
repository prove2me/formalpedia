-- Prove2me | Definitions.hex_9a.hex_f4.Def_DynApproxIdx_Main_NativeCommitEditDictionary
-- name    : DynApproxIdx_Main_NativeCommitEditDictionary
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T12:43:27.384088+00:00
-- url     : https://prove2.me/theorems/9af443d6-c873-5697-add6-4b2c0a36a660
-- title:
--   Preserve the emitted dictionary through the measured row commit
-- statement:
--   The live dictionary retains its published root and its entire reachable record set through side sampling, relay, row repair and header updates.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing.

import Definitions.hex_d1.hex_60.Def_DynApproxIdx_Main_NativeExecuteEditLayerOrigin
import Definitions.hex_d2.hex_c0.Def_DynApproxIdx_Main_NativeSignatureReachabilityTransport

namespace DynApproxIdx.Main.NativeCommitEditDictionary
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativePermanentSideArguments NativeExecuteEditLayer NativeFinishEditPatch NativeLazyParseSide NativeAllQuerySides
open SignatureArena SignatureProvenance

def nameTable (p : Plan) := (NumericParsePass.pack p.middleTable (p.right.rows p.edges p.current.sides)).2

def Spec : Prop :=
  ∀ (σ w : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (ω : ℕ→BitVec w) (c u v : Config w)
    (so sn wo wn words root lower : ℕ) (L' L'' : List ParseSymbol) (beforeCommit commitOut start : NatState) (done : Finset ℕ),
    let a := p.current
    let b := p.relay so sn L' L''
    let top := (p.update wo wn).top
    let state := (SignatureArena.observe v).put 50 root
    let table := nameTable p
    let trace := visit W.planes NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache c.coinPos
    a.top+wo+wn  ≤  a.U → a.arena.limit=a.U → a.arena.limit ≤ a.arena.C → a.U ≤ a.arena.jobs →
    160  ≤  a.table → rowAddress a.table a.pass+1 < lower → 160 ≤ lower → lower ≤ a.top →
    a.U ≤ b.oldDst → a.U ≤ b.newDst → a.U ≤ W.packets → a.U ≤ W.work → a.U ≤ W.journal → (∀i∈trace.log,a.U ≤ i) →
    Emitted p b wo wn root u v → NativeExecuteEditLayerOrigin.PublishedDictionary σ p wo wn root u v →
    let incoming := (SignatureArena.observe c).put 50 p.root
    optionPlaced p.radix (cap σ) a.top incoming 50 p.dictionary →
    (∀ i∈optional incoming 50 p.dictionary,lower ≤ i) →
    NativeExecuteEditLayerFramed.Frame p W cache ω c u v so sn L' L'' beforeCommit →
    Output a.mode a.arena a.pass a.layers a.table top words a.row (p.update wo wn).result a.old done beforeCommit commitOut →
    (∀i,i≠cutCell → i≠removeCell → i≠arrayCell → i≠lengthCell → start.mem i=commitOut.mem i) →
    optionPlaced p.radix (cap σ) (top+words) start (header+9) table ∧ start.mem (header+9)=root ∧
    optional start (header+9) table=optional state 50 table ∧
    ∀i∈optional start (header+9) table,lower ≤ i
end DynApproxIdx.Main.NativeCommitEditDictionary


