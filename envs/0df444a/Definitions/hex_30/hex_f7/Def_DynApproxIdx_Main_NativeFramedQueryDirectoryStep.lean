-- Prove2me | Definitions.hex_30.hex_f7.Def_DynApproxIdx_Main_NativeFramedQueryDirectoryStep
-- name    : DynApproxIdx_Main_NativeFramedQueryDirectoryStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:23:07.253358+00:00
-- url     : https://prove2.me/theorems/30f72a4a-38a6-5df7-9811-f098ac911e58
-- title:
--   Advance a query row while exposing the exact preserved words
-- statement:
--   The fixed-scale step binds the mode, runs the actual framed query layer and increments the physical directory cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6f.hex_a5.Def_DynApproxIdx_Main_NativeRunQueryDirectory
import Definitions.hex_ae.hex_1f.Def_DynApproxIdx_Main_NativeAdvanceQueryLevel
import Definitions.hex_a7.hex_f3.Def_DynApproxIdx_Main_NativePublishFramedQueryLayer
import Definitions.hex_b5.hex_1a.Def_DynApproxIdx_Main_NativeBindBridgedQueryLayout

namespace DynApproxIdx.Main.NativeFramedQueryDirectoryStep
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table count orderOps)
open NumericParsePass (models spells pack)
open NativeNumericFormation (Pass items wordsAt source)
open NativeInternedParsePass (symbols)
open NativeMeasuredSplice (Arena Result)
open NativeReplacementTree (build namedRows)
open NativeCompiledParseEdit (allocated)
open NativeNumericBatch (wordCharge)
open MeasuredSequence (splice)
open NativeRunFramedQueryLayer (sample)
open NativeMaterializeLayerSide (updates)
open TemporarySideJournal (Planes)
open NativeAllQuerySides (visit)
open NativeLazyParseSide (Cache cached)
open SignatureArena (observe optionPlaced)
open NativeSampledWholeLayer (selected)
open NativePatchRelay (spelling widthPlane)
open FixedScaleController (rowAddress rowAt)
open NativeRunAndPublishQueryLayer (Successor turn row publishCmd)
open FixedScaleQueryArena (frame planes work companion jobs packets widthPlane) in
def BoundLayout (U H N j depth : ℕ) (mode : Pass) (s d : NatState) : Prop :=
  let f := frame U H
  let p := planes U H N j (j/2)
  wordsAt d.mem f [NativeBindBridgedQueryLayout.high U H N j,companion U H (turn mode),depth,jobs U H] ∧
  wordsAt d.mem (f+10) [p.persistentSide,p.persistentFlag,p.querySide,p.queryFlag,packets U N H,work U N j] ∧
  wordsAt d.mem (f+17) [NativeBindBridgedQueryLayout.rowAt U H j,NativeBindBridgedQueryLayout.rawEnd U H mode,
    FixedScaleQueryArena.widthPlane U H,NativeBindBridgedQueryLayout.buffers U H (turn mode),
    NativeBindBridgedQueryLayout.rawEnd U H (turn mode)] ∧
  d.mem 59=NativeBindBridgedQueryLayout.rawEnd U H mode ∧ d.mem 60=NativeBindBridgedQueryLayout.rawEnd U H mode ∧
  d.input=s.input ∧ d.output=s.output ∧
  ∀i,i∉NativeBindBridgedQueryLayout.writtenRegs → ¬NativeBindBridgedQueryLayout.writes f i →
    Outside 64 i → d.mem i=s.mem i

structure Layer where
  top : ℕ
  src : ℕ
  last : ℕ
  base : ℕ
  cursor : ℕ
  low : ℕ
  work : ℕ
  journal : ℕ
  arena : Arena
  next : Successor
  width : ℕ → ℕ
  side : ℕ → Bool
  names : List ParseSymbol
  input : List ParseSymbol
  sideSet : Finset ParseSymbol
  ids : List ℕ
  table : Table
  live : Finset ℕ
  planes : Planes
  permanent : Cache
  temporary : Cache

def Layer.rows (q : Layer) (mode : Pass) := items mode q.side q.ids

def Layer.cost {w : ℕ} (q : Layer) (mode : Pass) (η : ℕ → BitVec w) (c : Config w) :=
  let rs := q.rows mode
  let trace := updates (sample mode) q.planes q.permanent q.temporary η (pack q.table rs).1 c.coinPos
  NativeRunFramedQueryLayer.budget mode q.arena q.width q.side (NativeMaterializeLayerSide.side (sample mode) q.permanent trace) q.ids q.table+
    ((publishCmd (turn mode)).emit.size+2)*(10*rs.length+20)

structure LayerReady {w : ℕ} (σ f N : ℕ) (q : Layer) (mode : Pass) (η : ℕ→BitVec w) (c : Config w) : Prop where
  layer : NativeRunFramedQueryLayer.Input σ q.top q.src q.last f N q.base q.cursor q.low q.work q.journal mode
    q.arena q.width q.side q.names q.input q.sideSet q.ids q.table q.live q.planes q.permanent q.temporary η c
  retain : NativeRetainFramedQueryLayer.Layout q.top q.last f N q.cursor q.low q.work q.journal q.arena q.planes
    (q.rows mode).length (pack q.table (q.rows mode)).1.length
  range : ∀id∈(pack q.table (q.rows mode)).1,id<N
  capacity : ∀nextSide : ℕ→Bool,q.top+wordCharge (count q.table+q.ids.length)*q.ids.length+
    allocated none 0 0 q.width nextSide (namedRows q.table (q.rows mode)) ≤ q.arena.limit
  plan : NativeRunAndPublishQueryLayer.Plan σ q.top f q.last N q.cursor q.work q.journal
    q.arena q.planes q.next mode q.width q.side q.ids q.table q.names (observe c)
  widthRegion : q.arena.jobs ≤ q.next.widthBase
  earlierWidths : ∀i<q.names.length,∀names ≤ wordCharge (count q.table+q.ids.length)*q.ids.length,∀nodes,
    let trace:=updates (sample mode) q.planes q.permanent q.temporary η (pack q.table (q.rows mode)).1 c.coinPos
    nodes ≤ allocated none 0 0 q.width (NativeMaterializeLayerSide.side (sample mode) q.permanent trace)
      (namedRows q.table (q.rows mode)) →
    NativeRetainFramedQueryLayer.Protected q.top names nodes q.last f q.cursor q.low q.work q.journal q.arena
      (pack q.table (q.rows mode)).1 (q.rows mode).length trace (q.next.widthBase+i)
  lengths : ∀x∈symbols mode q.sideSet q.input,x.spell.length < cap σ
  width : 8*((publishCmd (turn mode)).degree+1)*Nat.clog 2 (σ+3) ≤ w

def LayerResult {w : ℕ} (q : Layer) (f N : ℕ) (mode : Pass) (η : ℕ → BitVec w)
    (c d : Config w) (names nodes root : ℕ) (done : Finset ℕ) (L' : List ParseSymbol) : Prop :=
  let rs := q.rows mode
  let trace := updates (sample mode) q.planes q.permanent q.temporary η (pack q.table rs).1 c.coinPos
  let side' := NativeMaterializeLayerSide.side (sample mode) q.permanent trace
  q.names <+: L' ∧ L'.length ≤ q.names.length+q.ids.length ∧ models (pack q.table rs).2 L' ∧
  spells L' (pack q.table rs).1 (symbols mode q.sideSet q.input) ∧
  d.coinPos=trace.coins ∧
  Result (turn mode) q.arena (q.top+names) nodes (splice orderOps none 0 0 (build q.width side' (namedRows q.table rs))) done (observe d) ∧
  (d.mem 54).toNat=root ∧
  cached d.mem q.planes.persistentSide q.planes.persistentFlag N q.permanent ∧
  cached d.mem q.planes.querySide q.planes.queryFlag N trace.cache ∧
  (d.mem (f+16)).toNat=q.journal+trace.log.length ∧ TemporarySideJournal.logAt q.journal trace.log (observe d).mem ∧
  rowAt (observe d).mem q.next.D q.next.row (row (turn mode) q.work q.arena.C rs.length root) ∧
  (d.mem 62).toNat=rowAddress q.next.D q.next.row ∧ (d.mem 63).toNat=f ∧
  (d.mem 6).toNat=q.top+names+nodes ∧
  optionPlaced q.arena.B q.arena.R (q.top+names+nodes) (observe d) 50 (pack q.table rs).2 ∧
  wordsAt (observe d).mem q.next.nextSource (source (spelling L') side' (pack q.table rs).1) ∧
  widthPlane q.next.widthBase (observe d).mem L' ∧
  (d.mem 57).toNat=q.next.nextSource+3*rs.length ∧ (d.mem 58).toNat=q.next.nextSource ∧
  (d.mem 59).toNat=q.next.nextLimit ∧ (d.mem 60).toNat=q.next.nextLimit ∧
  (∀i,f+22 ≤ i → d.mem i=c.mem i) ∧
  (∀i,NativePublishFramedQueryLayer.Preserved q.top names nodes q.last f q.cursor q.low q.work q.journal
    q.arena q.next q.table rs trace i → d.mem i=c.mem i) ∧ d.input=c.input ∧ d.output=c.output

def bind (mode : Pass) := NativeBindBridgedQueryLayout.program mode
def bump := NativeAdvanceQueryLevel.program
def layerAt (mode : Pass) (pc : ℕ) := pc+(bind mode).emit.size
def bumpAt (mode : Pass) (pc : ℕ) := NativePublishFramedQueryLayer.endAt mode (layerAt mode pc)
def endAt (mode : Pass) (pc : ℕ) := bumpAt mode pc+bump.emit.size
def code (mode : Pass) (pc : ℕ) : Program :=
  (bind mode).emit.code pc ++
  (NativePublishFramedQueryLayer.code mode (layerAt mode pc) ++ bump.emit.code (bumpAt mode pc))

def Ready {w : ℕ} (σ U H N j depth rate : ℕ) (mode : Pass) (η : ℕ → BitVec w) (c : Config w) : Prop :=
  let f := FixedScaleQueryArena.frame U H
  256 ≤ U ∧ 16*(H+1)*N ≤ U ∧ j < H ∧ H < cap σ ∧ f+32 < cap σ ∧ depth < cap σ ∧
  (c.mem 63).toNat=f ∧ wordsAt (observe c).mem (f+24) [j,H,U,N,depth] ∧
  8*((bind mode).degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(bump.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  ∀u : Config w,BoundLayout U H N j depth mode (observe c) (observe u) → u.coinPos=c.coinPos →
    ∃q : Layer,LayerReady σ f N q mode η u ∧ q.cost mode η u ≤ rate

def Spec : Prop :=
  (∀ (σ w U H N j depth rate pc : ℕ) (mode : Pass) (η : ℕ → BitVec w) (P : Program) (c : Config w),
    Ready σ U H N j depth rate mode η c → c.pc=pc → At P pc (code mode pc) →
    ∃ (cost : ℕ) (u v : Config w) (q : Layer) (names nodes root : ℕ) (done : Finset ℕ) (L' : List ParseSymbol),
      cost ≤ ((bind mode).emit.size+2)*22+rate+(bump.emit.size+2) ∧
      let f := FixedScaleQueryArena.frame U H
      let d := run P η c cost
      BoundLayout U H N j depth mode (observe c) (observe u) ∧ u.coinPos=c.coinPos ∧
      LayerReady σ f N q mode η u ∧ LayerResult q f N mode η u v names nodes root done L' ∧
      d.pc=endAt mode pc ∧ (d.mem (f+24)).toNat=j+1 ∧ (d.mem 63).toNat=f ∧
      (∀i,Outside 64 i → i≠f+24 → d.mem i=v.mem i) ∧
      d.coinPos=v.coinPos ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀i < cost,¬IsCompleted P (run P η c i)) ∧ ∀i ≤ cost,usedCells (run P η c i)≤usedCells c+cost) ∧
  ∀mode pc,pc+(code mode pc).length=endAt mode pc
end DynApproxIdx.Main.NativeFramedQueryDirectoryStep


