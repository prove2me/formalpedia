-- Prove2me | Definitions.hex_16.hex_fd.Def_DynApproxIdx_Main_NativeScopedQueryDirectoryStep
-- name    : DynApproxIdx_Main_NativeScopedQueryDirectoryStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:02:11.100888+00:00
-- url     : https://prove2.me/theorems/16fd46d0-d475-54a7-81bd-a52b7599ff3a
-- title:
--   Execute one query directory step under the scoped layer contract
-- statement:
--   One step of the fixed-scale query directory binds the bridged layout, runs and publishes the layer from the scoped contract, and advances the level counter.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_30.hex_f7.Def_DynApproxIdx_Main_NativeFramedQueryDirectoryStep
import Definitions.hex_e1.hex_97.Def_DynApproxIdx_Main_NativePublishScopedQueryLayer
import Definitions.hex_6f.hex_a5.Def_DynApproxIdx_Main_NativeRunQueryDirectory
import Definitions.hex_ae.hex_1f.Def_DynApproxIdx_Main_NativeAdvanceQueryLevel
import Definitions.hex_a7.hex_f3.Def_DynApproxIdx_Main_NativePublishFramedQueryLayer
import Definitions.hex_b5.hex_1a.Def_DynApproxIdx_Main_NativeBindBridgedQueryLayout

namespace DynApproxIdx.Main.NativeScopedQueryDirectoryStep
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
open NativeFramedQueryDirectoryStep (Layer LayerResult BoundLayout bind bump layerAt bumpAt endAt code)

/-- Readiness of one directory layer under the scoped layer contract. -/
structure LayerReady {w : ℕ} (σ f N : ℕ) (q : Layer) (mode : Pass) (η : ℕ→BitVec w) (c : Config w) : Prop where
  layer : NativeRunScopedQueryLayer.Input σ q.top q.src q.last f N q.base q.cursor q.low q.work q.journal mode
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
end DynApproxIdx.Main.NativeScopedQueryDirectoryStep


