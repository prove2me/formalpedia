-- Prove2me | Definitions.hex_ca.hex_73.Def_DynApproxIdx_Main_NativeQueryDirectoryStep
-- name    : DynApproxIdx_Main_NativeQueryDirectoryStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:32:34.165217+00:00
-- url     : https://prove2.me/theorems/ca73cb3f-04d7-5b29-890b-7d1647eacd31
-- title:
--   Execute one physical query-directory step
-- statement:
--   The word RAM binds the actual arenas, publishes the complete measured layer and increments the physical level counter.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6f.hex_a5.Def_DynApproxIdx_Main_NativeRunQueryDirectory
import Definitions.hex_ae.hex_1f.Def_DynApproxIdx_Main_NativeAdvanceQueryLevel
import Definitions.hex_d1.hex_52.Def_DynApproxIdx_Main_NativeQueryLayerPublicationFrame

namespace DynApproxIdx.Main.NativeQueryDirectoryStep
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table)
open NumericParsePass (models spells pack)
open NativeNumericFormation (Pass items wordsAt source)
open NativeInternedParsePass (symbols)
open NativeMeasuredSplice (Arena)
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
  wordsAt d.mem f [work U N j,companion U H (turn mode),depth,jobs U H] ∧
  wordsAt d.mem (f+10) [p.persistentSide,p.persistentFlag,p.querySide,p.queryFlag,packets U N H,work U N j] ∧
  wordsAt d.mem (f+17) [NativeBindQueryLayerLayout.rowAt U H j,NativeBindQueryLayerLayout.rawEnd U H mode,
    FixedScaleQueryArena.widthPlane U H,NativeBindQueryLayerLayout.buffers U H (turn mode),
    NativeBindQueryLayerLayout.rawEnd U H (turn mode)] ∧
  d.mem 59=NativeBindQueryLayerLayout.rawEnd U H mode ∧ d.mem 60=NativeBindQueryLayerLayout.rawEnd U H mode ∧
  d.input=s.input ∧ d.output=s.output ∧
  ∀i,i∉NativeBindQueryLayerLayout.writtenRegs → ¬NativeBindQueryLayerLayout.writes f i →
    Outside 64 i → d.mem i=s.mem i

structure Layer where
  top : ℕ
  src : ℕ
  last : ℕ
  base : ℕ
  cursor : ℕ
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
  let trace := visit q.planes q.permanent η (pack q.table rs).1 q.temporary c.coinPos
  NativeSampledWholeLayer.budget mode (turn mode) q.arena q.width q.side (selected q.permanent trace) q.ids q.table+
    ((publishCmd (turn mode)).emit.size+2)*(10*rs.length+20)

structure LayerReady {w : ℕ} (σ f N : ℕ) (q : Layer) (mode : Pass) (c : Config w) : Prop where
  sampled : NativeSampledWholeLayer.Input σ w q.top q.src q.last f N q.base q.cursor q.work q.journal mode (turn mode)
    q.arena q.width q.side q.names q.input q.sideSet q.ids q.table q.live q.planes q.permanent q.temporary c
  retain : NativeRetainSeparatedQueryLayer.Protection q.top q.last f N q.cursor q.work q.journal q.arena q.planes
    (q.rows mode).length (pack q.table (q.rows mode)).1.length
  plan : NativeRunAndPublishQueryLayer.Plan σ q.top f q.last N q.cursor q.work q.journal
    q.arena q.planes q.next mode q.width q.side q.ids q.table q.names (observe c)
  lengths : ∀x∈symbols mode q.sideSet q.input,x.spell.length < cap σ
  width : 8*((publishCmd (turn mode)).degree+1)*Nat.clog 2 (σ+3) ≤ w

def LayerResult {w : ℕ} (q : Layer) (f N : ℕ) (mode : Pass) (η : ℕ → BitVec w)
    (c d : Config w) (names nodes root : ℕ) (L' : List ParseSymbol) : Prop :=
  let rs := q.rows mode
  let trace := visit q.planes q.permanent η (pack q.table rs).1 q.temporary c.coinPos
  let side' := selected q.permanent trace
  q.names <+: L' ∧ L'.length ≤ q.names.length+q.ids.length ∧ models (pack q.table rs).2 L' ∧
  spells L' (pack q.table rs).1 (symbols mode q.sideSet q.input) ∧
  d.coinPos=trace.coins ∧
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
  (∀i,f+22 ≤ i → d.mem i=c.mem i) ∧ d.input=c.input ∧ d.output=c.output

def bind (mode : Pass) := NativeBindQueryLayerLayout.program mode
def bump := NativeAdvanceQueryLevel.program
def layerAt (mode : Pass) (pc : ℕ) := pc+(bind mode).emit.size
def bumpAt (mode : Pass) (pc : ℕ) := NativeRunAndPublishQueryLayer.endAt mode (layerAt mode pc)
def endAt (mode : Pass) (pc : ℕ) := bumpAt mode pc+bump.emit.size
def code (mode : Pass) (pc : ℕ) : Program :=
  (bind mode).emit.code pc ++
  (NativeRunAndPublishQueryLayer.code mode (layerAt mode pc) ++ bump.emit.code (bumpAt mode pc))

def Ready {w : ℕ} (σ U H N j depth rate : ℕ) (mode : Pass) (η : ℕ → BitVec w) (c : Config w) : Prop :=
  let f := FixedScaleQueryArena.frame U H
  256 ≤ U ∧ 16*(H+1)*N ≤ U ∧ j < H ∧ H < cap σ ∧ f+32 < cap σ ∧ depth < cap σ ∧
  (c.mem 63).toNat=f ∧ wordsAt (observe c).mem (f+24) [j,H,U,N,depth] ∧
  8*((bind mode).degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(bump.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  ∀u : Config w,BoundLayout U H N j depth mode (observe c) (observe u) → u.coinPos=c.coinPos →
    ∃q : Layer,LayerReady σ f N q mode u ∧ q.cost mode η u ≤ rate

def Spec : Prop :=
  (∀ (σ w U H N j depth rate pc : ℕ) (mode : Pass) (η : ℕ → BitVec w) (P : Program) (c : Config w),
    Ready σ U H N j depth rate mode η c → c.pc=pc → At P pc (code mode pc) →
    ∃ (cost : ℕ) (u v : Config w) (q : Layer) (names nodes root : ℕ) (L' : List ParseSymbol),
      cost ≤ ((bind mode).emit.size+2)*22+rate+(bump.emit.size+2) ∧
      let f := FixedScaleQueryArena.frame U H
      let d := run P η c cost
      BoundLayout U H N j depth mode (observe c) (observe u) ∧ u.coinPos=c.coinPos ∧
      LayerReady σ f N q mode u ∧ LayerResult q f N mode η u v names nodes root L' ∧
      d.pc=endAt mode pc ∧ (d.mem (f+24)).toNat=j+1 ∧ (d.mem 63).toNat=f ∧
      (∀i,Outside 64 i → i≠f+24 → d.mem i=v.mem i) ∧
      d.coinPos=v.coinPos ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀i < cost,¬IsCompleted P (run P η c i)) ∧ ∀i ≤ cost,usedCells (run P η c i)≤usedCells c+cost) ∧
  ∀mode pc,pc+(code mode pc).length=endAt mode pc
end DynApproxIdx.Main.NativeQueryDirectoryStep


