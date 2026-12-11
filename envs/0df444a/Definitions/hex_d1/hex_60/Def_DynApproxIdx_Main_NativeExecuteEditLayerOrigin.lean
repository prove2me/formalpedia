-- Prove2me | Definitions.hex_d1.hex_60.Def_DynApproxIdx_Main_NativeExecuteEditLayerOrigin
-- name    : DynApproxIdx_Main_NativeExecuteEditLayerOrigin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T12:41:26.499643+00:00
-- url     : https://prove2.me/theorems/d160ac2d-a229-5819-b165-2cc7478c8686
-- title:
--   Native edit layer with dictionary provenance
-- statement:
--   Each native edit layer publishes a placed dictionary at its actual emitted root. Every reachable record below the original allocator belongs to the input dictionary. The edit also publishes the repaired parse row with the exact memory frame.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing.

import Definitions.hex_d7.hex_d8.Def_DynApproxIdx_Main_NativeExecuteEditLayerFramed
import Definitions.hex_44.hex_66.Def_DynApproxIdx_Main_NativeEmitParentPatchOrigin

namespace DynApproxIdx.Main.NativeExecuteEditLayerOrigin
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides FixedScaleController DirectoryParseRepair NativePatchWindowLoad
open NativePermanentSideArguments NativeMeasuredSplice NativeNumericFormation NativeReplacementTree MeasuredParseEndpoints NativeEditFringes
open NativePatchRelay NativeNumericBatch NativeInternedParsePass NumericParsePass OrderedNameTable NativeFinishEditPatch
open NativeExecutePatchPair NativeAdvanceEditPatchHeader
open NativeExecuteEditLayer

open NativeExecuteEditLayerFramed (Frame)
open SignatureProvenance (optional)

def ParentReadyAt {bits : ℕ} (σ : ℕ) (p : Plan) (u : Config bits) :=
  let a := p.current
  let width := a.widths
  let side := a.sides
  DualPatchFringes.Input p.op a.arena a.table a.pass a.layers a.top a.U a.row a.original a.old
    p.decode p.name a.cut p.oldMiddle p.newMiddle p.before p.after width side (TemporarySideJournal.observe u) ∧
  NativePrepareEditPatchBuffers.origin p.op a.original p.decode a.cut < a.arena.R ∧
  8*((NativePrepareEditPatchBuffers.program p.op).degree+1)*Nat.clog 2 (σ+3) ≤ bits ∧ WordWidth σ bits p.edges ∧
  ∀d : Config bits, NativePrepareEditPatchBuffers.Result p.op a.U a.cut p.oldMiddle p.newMiddle a.original
    p.decode p.name p.before p.after width side (TemporarySideJournal.observe u) (TemporarySideJournal.observe d) →
    Ready σ p.radix a.top p.root .old p.edges p.left width side p.dictionary p.vocabulary d ∧
    NativeExecutePatchPairOrigin.ReadyAfterOld σ p.radix a.top p.root p.edges p.left p.right width side p.dictionary p.vocabulary d ∧
    ∀i∈optional ((SignatureArena.observe d).put 50 p.root) 50 p.dictionary,160 ≤ i

/-- The window pair's published dictionary and the source records it reuses. -/
def PublishedDictionary {bits : ℕ} (σ : ℕ) (p : Plan) (wo wn root : ℕ) (u v : Config bits) :=
  let input := (SignatureArena.observe u).put 50 p.root
  let output := (SignatureArena.observe v).put 50 root
  let table := (pack p.middleTable (p.right.rows p.edges p.current.sides)).2
  SignatureArena.optionPlaced p.radix (cap σ) (p.current.top+wo+wn) output 50 table ∧
  (∀i∈optional output 50 table,158 ≤ i) ∧
  ∀i∈optional output 50 table,i < p.current.top → i∈optional input 50 p.dictionary

/-- `NativeExecuteEditLayer.Spec`, additionally relating the state before the row commit to the
layer's input and carrying the actual dictionary through the emitted state `v`. -/
def Spec := ∀ (σ w N base pc : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  BankReady σ p c → (∀u:Config w,BankFrame p c u → ParentReadyAt σ p u) →
  (∀ (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol) (u v : Config w),
    let b:=p.relay so sn L' L''
    BankFrame p c u → Emitted p b wo wn root u v → PublishedDictionary σ p wo wn root u v → FinishReady σ N base (p.update wo wn) b W cache ω v) →
  At P pc (code pc p.op) → c.pc=pc →
  ∃ (cost wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol) (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    Outcome N pc p W cache P ω c cost wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
    Frame p W cache ω c u v so sn L' L'' beforeCommit ∧ PublishedDictionary σ p wo wn root u v
end DynApproxIdx.Main.NativeExecuteEditLayerOrigin


