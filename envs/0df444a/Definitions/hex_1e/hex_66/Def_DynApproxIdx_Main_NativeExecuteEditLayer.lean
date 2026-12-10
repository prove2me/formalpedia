-- Prove2me | Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
-- name    : DynApproxIdx_Main_NativeExecuteEditLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:31:56.530702+00:00
-- url     : https://prove2.me/theorems/1e661ed1-7c05-5191-8582-8f67ed50a651
-- title:
--   Complete physical edit layer
-- statement:
--   The program selects a free descriptor bank, emits both parent patches, obtains the permanent partition bits used for the relay, commits the current measured row, and publishes the controls for the next one.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_66.hex_31.Def_DynApproxIdx_Main_NativeFinishEditPatch
import Definitions.hex_2b.hex_40.Def_DynApproxIdx_Main_NativeEmitParentPatch

namespace DynApproxIdx.Main.NativeExecuteEditLayer
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides FixedScaleController DirectoryParseRepair NativePatchWindowLoad
open NativePermanentSideArguments NativeMeasuredSplice NativeNumericFormation NativeReplacementTree MeasuredParseEndpoints NativeEditFringes
open NativePatchRelay NativeNumericBatch NativeInternedParsePass NumericParsePass OrderedNameTable NativeFinishEditPatch
open NativeExecutePatchPair NativeAdvanceEditPatchHeader

structure Plan where
  current : RowUpdate
  op : FragmentPass
  radix : ℕ
  root : ℕ
  bank : ℕ
  decode : ℕ→ParseSymbol
  name : ParseSymbol→ℕ
  oldMiddle : ℕ
  newMiddle : ℕ
  before : List ℕ
  after : List ℕ
  beforeTokens : Tokens
  afterTokens : Tokens
  dictionary : Table
  vocabulary : List ParseSymbol

def Plan.pre (p : Plan) := (sequence p.decode (DualPatchFringes.form p.current.original)).take p.current.cut
def Plan.suf (p : Plan) := (sequence p.decode (DualPatchFringes.form p.current.original)).drop (p.current.cut+p.before.length)
def Plan.edges (p : Plan) := NativeEmitParentPatch.edges p.op p.name p.pre p.suf
def Plan.left (p : Plan) := NativeEmitParentPatch.window p.edges p.oldMiddle (oldEnd p.bank p.current.U p.current.pass) p.before p.beforeTokens
def Plan.right (p : Plan) := NativeEmitParentPatch.window p.edges p.newMiddle (newEnd p.bank p.current.U p.current.pass) p.after p.afterTokens
def Plan.patch (p : Plan) := LocalParseSplice.lift p.op (info p.op p.pre) (info p.op p.suf) p.beforeTokens p.afterTokens
def Plan.middleTable (p : Plan) := (pack p.dictionary (p.left.rows p.edges p.current.sides)).2
def Plan.relay (p : Plan) (oldSrc newSrc : ℕ) (L' L'' : List ParseSymbol) : RelayData :=
  ⟨oldSrc,p.oldMiddle,newSrc,p.newMiddle,p.current.widths,p.dictionary,p.left.rows p.edges p.current.sides,p.right.rows p.edges p.current.sides,
    p.vocabulary,L',L'',p.patch.old,p.patch.new,p.patch.start⟩
def Plan.update (p : Plan) (wo wn : ℕ) : RowUpdate := {p.current with top:=p.current.top+wo+wn}

def parentAt (pc : ℕ) := pc+selectBank.emit.size
def relayAt (pc : ℕ) (op : FragmentPass) := NativeEmitParentPatch.endAt (parentAt pc) op
def endAt (pc : ℕ) (op : FragmentPass) := NativeFinishEditPatch.endAt (relayAt pc op) (NativeParseInfo.kind op)
def code (pc : ℕ) (op : FragmentPass) : Program := selectBank.emit.code pc ++
  (NativeEmitParentPatch.code (parentAt pc) op ++ NativeFinishEditPatch.code (relayAt pc op) (NativeParseInfo.kind op))

def Plan.parentBudget (p : Plan) :=
  ((NativePrepareEditPatchBuffers.program p.op).emit.size+2)*NativePrepareEditPatchBuffers.budget p.current.original+
  NativeExecutePatchWindow.budget .old p.edges.mode (count p.dictionary+p.left.size p.edges) (p.left.size p.edges)+
  NativeExecutePatchWindow.budget .new p.edges.mode (count p.middleTable+p.right.size p.edges) (p.right.size p.edges)

def BankReady {w : ℕ} (σ : ℕ) (p : Plan) (c : Config w) :=
  p.current.arena.R=cap σ ∧ p.current.mode=NativeParseInfo.kind p.op ∧
  159 < cap σ ∧ p.bank < cap σ ∧ p.current.U < cap σ ∧ p.current.pass < cap σ ∧
  (c.mem patchBase).toNat=p.bank ∧ (c.mem (header+7)).toNat=p.current.U ∧ (c.mem passCell).toNat=p.current.pass ∧
  8*(selectBank.degree+1)*Nat.clog 2 (σ+3) ≤ w

def BankFrame {w : ℕ} (p : Plan) (c u : Config w) :=
  (u.mem (limitField .old)).toNat=p.left.limit ∧ (u.mem (limitField .new)).toNat=p.right.limit ∧
  u.coinPos=c.coinPos ∧ (∀i,Outside 64 i → i≠limitField .old → i≠limitField .new → u.mem i=c.mem i)

def ParentReady {bits : ℕ} (σ : ℕ) (p : Plan) (u : Config bits) :=
  let a:=p.current
  let w:=a.widths
  let side:=a.sides
  DualPatchFringes.Input p.op a.arena a.table a.pass a.layers a.top a.U a.row a.original a.old p.decode p.name a.cut p.oldMiddle p.newMiddle p.before p.after w side (TemporarySideJournal.observe u) ∧
  NativePrepareEditPatchBuffers.origin p.op a.original p.decode a.cut < a.arena.R ∧
  8*((NativePrepareEditPatchBuffers.program p.op).degree+1)*Nat.clog 2 (σ+3) ≤ bits ∧ WordWidth σ bits p.edges ∧
  ∀d:Config bits,NativePrepareEditPatchBuffers.Result p.op a.U a.cut p.oldMiddle p.newMiddle a.original p.decode p.name p.before p.after w side (TemporarySideJournal.observe u) (TemporarySideJournal.observe d) →
    Ready σ p.radix a.top p.root .old p.edges p.left w side p.dictionary p.vocabulary d ∧
    ReadyAfterOld σ p.radix a.top p.edges p.left p.right w side p.dictionary p.vocabulary d

def Emitted {bits : ℕ} (p : Plan) (b : RelayData) (wo wn root : ℕ) (s d : Config bits) :=
  let a:=p.current
  wo ≤ wordCharge (count p.dictionary+p.left.size p.edges)*(p.left.size p.edges) ∧
  wn ≤ wordCharge (count p.middleTable+p.right.size p.edges)*(p.right.size p.edges) ∧
  p.vocabulary <+: b.L' ∧ b.L' <+: b.L'' ∧ models b.newTable b.L' ∧ models (pack b.newTable b.newRows).2 b.L'' ∧
  (d.mem savedOrigin).toNat=p.patch.start ∧ (d.mem NativePatchWindowCommit.topField).toNat=a.top+wo+wn ∧
  (d.mem NativePatchWindowCommit.rootField).toNat=root ∧ (d.mem (startField .old)).toNat=b.oldSrc ∧ (d.mem (startField .old+1)).toNat=p.patch.old.length ∧
  (d.mem (startField .new)).toNat=b.newSrc ∧ (d.mem (startField .new+1)).toNat=p.patch.new.length ∧
  wordsAt (TemporarySideJournal.observe d).mem b.oldSrc (named a.widths p.dictionary b.oldRows) ∧ wordsAt (TemporarySideJournal.observe d).mem b.newSrc (named a.widths p.middleTable b.newRows) ∧
  spells b.L' b.oldIDs p.patch.old ∧ spells b.L'' b.newIDs p.patch.new ∧ spans a.widths b.oldRows p.patch.old ∧ spans a.widths b.newRows p.patch.new ∧
  (∀i,DualPatchFringes.kept a.U p.oldMiddle p.newMiddle p.before.length p.after.length i → i≠savedOrigin →
      (i < a.top ∨ a.top+wo+wn ≤ i) → (i < b.oldSrc ∨ p.left.limit ≤ i) → (i < b.newSrc ∨ p.right.limit ≤ i) →
      i≠NativePatchWindowCommit.topField → i≠NativePatchWindowCommit.rootField → i≠startField .old → i≠startField .old+1 →
      i≠startField .new → i≠startField .new+1 → d.mem i=s.mem i) ∧ d.coinPos=s.coinPos

def FinishReady {w : ℕ} (σ N base : ℕ) (a : RowUpdate) (b : RelayData) (W : Workspace) (cache : Cache)
    (ω : ℕ→BitVec w) (c : Config w) :=
  let p:=W.planes
  let trace:=visit p NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache c.coinPos
  let side:=fun i=>(trace.cache i).getD false
  NativePermanentPatchSides.Ready σ N base a.U b.oldSrc .old b.oldIDs W cache c ∧
  NativePermanentPatchSidePair.ReadyAfterOld σ N base a.U b.newSrc b.oldIDs b.newIDs W cache ω c ∧ (∀i∈(b.oldIDs++b.newIDs),i<N) ∧
  (∀i,i<N → Safe a b (p.querySide+i) ∧ Safe a b (p.queryFlag+i)) ∧
  8*((NativeRelayCommitPatch.program a.mode).degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  ∀u:Config w,u.coinPos=trace.coins → cached u.mem p.querySide p.queryFlag N trace.cache →
    (∀i,128 ≤ i → NativePermanentPatchSidePair.Protected W (b.oldIDs++b.newIDs) trace.log i → u.mem i=c.mem i) →
    RelayReady a b W side (TemporarySideJournal.observe u)

def Outcome {w : ℕ} (N pc : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (P : Program) (ω : ℕ→BitVec w) (c : Config w)
    (cost wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol) (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ) :=
    let a:=p.update wo wn
    let b:=p.relay so sn L' L''
    let trace:=visit W.planes NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache c.coinPos
    let side:=fun i=>(trace.cache i).getD false
    cost ≤ (selectBank.emit.size+2)*2+p.parentBudget+NativeFinishEditPatch.budget a b ∧ words ≤ NativeRelayCommitPatch.charge a.layers ∧
    Emitted p b wo wn root u v ∧ let d:=run P ω c cost
    d.pc=endAt pc p.op ∧ d.coinPos=trace.coins ∧ cached d.mem W.side W.flag N trace.cache ∧
    DirectoryParseRepair.Output a.mode a.arena a.pass a.layers a.table a.top words a.row a.result a.old done beforeCommit commitOut ∧
    Matches start (view d) ∧ start.mem passCell=a.pass+1 ∧ start.mem (header+8)=a.top+words ∧ start.mem (header+4)=a.table ∧ start.mem (header+5)=a.layers ∧
    start.mem cutCell=b.rank ∧ start.mem removeCell=b.oldRows.length ∧ start.mem arrayCell=b.newSrc ∧ start.mem lengthCell=b.newRows.length ∧
    (∀i,i≠cutCell → i≠removeCell → i≠arrayCell → i≠lengthCell → start.mem i=commitOut.mem i) ∧
    (∀l r,l<a.layers → rowAt commitOut.mem a.table l r → rowAt start.mem a.table l r) ∧
    wordsAt start.mem b.oldDst (source (spelling b.L') side b.oldIDs) ∧ wordsAt start.mem b.newDst (source (spelling b.L'') side b.newIDs) ∧
    widthPlane (DualPatchFringes.widths a.U) start.mem b.L'' ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,
      usedCells (run P ω c i) ≤ usedCells c+↑cost+↑(7*(b.oldIDs.length+b.newIDs.length))

def Spec := ∀ (σ w N base pc : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  BankReady σ p c → (∀u:Config w,BankFrame p c u → ParentReady σ p u) →
  (∀ (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol) (u v : Config w),
    let b:=p.relay so sn L' L''
    BankFrame p c u → Emitted p b wo wn root u v → FinishReady σ N base (p.update wo wn) b W cache ω v) →
  At P pc (code pc p.op) → c.pc=pc →
  ∃ (cost wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol) (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    Outcome N pc p W cache P ω c cost wo wn words root so sn L' L'' u v start beforeCommit commitOut done
end DynApproxIdx.Main.NativeExecuteEditLayer


