-- Prove2me | Definitions.hex_b8.hex_ae.Def_DynApproxIdx_Main_NativeRunAndPublishQueryLayer
-- name    : DynApproxIdx_Main_NativeRunAndPublishQueryLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:14:55.383586+00:00
-- url     : https://prove2.me/theorems/b8ae5b4b-4097-5beb-9df0-9e93b24fc939
-- title:
--   Build and publish one complete query layer on the word RAM
-- statement:
--   One native fragment interns a query layer, samples its actual sides, builds the measured tree and publishes the successor row and triples.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b6.hex_0d.Def_DynApproxIdx_Main_NativeSampledLayerPopulation
import Definitions.hex_dc.hex_8c.Def_DynApproxIdx_Main_NativeRetainSeparatedQueryLayer
import Definitions.hex_59.hex_76.Def_DynApproxIdx_Main_NativeContinueSeparatedQueryFrame

namespace DynApproxIdx.Main.NativeRunAndPublishQueryLayer
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table count orderOps)
open NumericParsePass (models spells pack)
open MeasuredSequence (splice)
open NativeNumericFormation (Pass items wordsAt source)
open NativeNumericBatch (wordCharge)
open NativeInternedParsePass (symbols spans)
open NativeReplacementTree (namedRows build)
open NativeMeasuredSplice (Arena Result)
open NativeCompiledParseEdit (allocated)
open TemporarySideJournal (Planes)
open NativeAllQuerySides (visit)
open NativeLazyParseSide (Cache cached)
open SignatureArena (observe optionPlaced)
open NativeSampledWholeLayer (selected)
open NativePatchRelay (spelling widthPlane)
open FixedScaleController (PassRow rowAddress rowAt)

structure Successor where
  D : ℕ
  row : ℕ
  widthBase : ℕ
  nextSource : ℕ
  nextLimit : ℕ

def half : Pass → Bool | .runs=>false | .pairs=>true
def publishCmd (next : Pass) := NativeContinueSampledQueryLayer.program (half next)
def turn : Pass → Pass | .runs=>.pairs | .pairs=>.runs
def tailAt (mode : Pass) (pc : ℕ) := NativeSampledWholeLayer.endAt mode (turn mode) pc
def endAt (mode : Pass) (pc : ℕ) := tailAt mode pc+(publishCmd (turn mode)).emit.size
def code (mode : Pass) (pc : ℕ) : Program :=
  NativeSampledWholeLayer.code mode (turn mode) pc ++ (publishCmd (turn mode)).emit.code (tailAt mode pc)
def row (next : Pass) (work C pop root : ℕ) : PassRow := ⟨root,pop,half next,work,C⟩

structure Plan (σ top frame last N cursor work journal : ℕ) (a : Arena) (p : Planes) (b : Successor)
    (mode : Pass) (width : ℕ → ℕ) (side : ℕ → Bool) (xs : List ℕ) (t : Table) (L : List ParseSymbol) (s : NatState) : Prop where
  ramBound : a.R=cap σ
  bindRoom : 160 < cap σ ∧ frame+22 < cap σ ∧ last < cap σ ∧ b.nextLimit < cap σ ∧ work < cap σ ∧ a.C < cap σ
  relay : let r:=items mode side xs
    NativePatchRelay.Layout (cap σ) (last-6*r.length) b.nextSource b.widthBase work r.length (L.length+xs.length)
  headers : s.mem frame=work ∧ s.mem (frame+1)=a.C ∧ wordsAt s.mem (frame+17)
    [rowAddress b.D b.row,last,b.widthBase,b.nextSource,b.nextLimit]
  directory : 128 ≤ rowAddress b.D b.row ∧ rowAddress b.D b.row+5 < cap σ ∧ a.jobs+a.limit ≤ rowAddress b.D b.row
  separation : let r:=items mode side xs
    rowAddress b.D b.row+5 ≤ min (last-6*r.length) b.nextSource ∧ rowAddress b.D b.row+5 ≤ frame ∧
      b.nextSource+3*r.length ≤ frame ∧ b.widthBase+L.length+xs.length ≤ frame ∧
      (rowAddress b.D b.row+5 ≤ b.widthBase ∨ b.widthBase+L.length+xs.length ≤ rowAddress b.D b.row) ∧
      (rowAddress b.D b.row+5 ≤ work ∨ work+L.length+xs.length ≤ rowAddress b.D b.row)
  capacity : ∀nextSide : ℕ → Bool,
    top+wordCharge (count t+xs.length)*xs.length+
      allocated none 0 0 width nextSide (namedRows t (items mode side xs)) ≤ min (rowAddress b.D b.row) b.widthBase
  widthImage : widthPlane b.widthBase s.mem L
  widthKept : ∀i<L.length,∀allocated ≤ wordCharge (count t+xs.length)*xs.length,
    let r:=items mode side xs
    NativeRetainSeparatedQueryLayer.Protected top allocated (last-6*r.length) last frame N cursor work journal a p
      (pack t r).1.length (b.widthBase+i)
  lengthFit : let r:=items mode side xs
    6*r.length ≤ last ∧ r.length < cap σ
  cacheKept : let r:=items mode side xs
    ∀i,((p.persistentSide ≤ i ∧ i < p.persistentSide+N) ∨ (p.persistentFlag ≤ i ∧ i < p.persistentFlag+N) ∨
      (p.querySide ≤ i ∧ i < p.querySide+N) ∨ (p.queryFlag ≤ i ∧ i < p.queryFlag+N) ∨
      (journal ≤ i ∧ i < journal+2*(pack t r).1.length) ∨ i=frame+16) →
    NativeContinueSeparatedQueryFrame.Protected b.D b.row b.nextSource b.widthBase t r i

def Spec : Prop :=
  ∀ (σ w top src last frame N base cursor work journal : ℕ) (mode : Pass) (a : Arena) (b : Successor)
    (width : ℕ → ℕ) (side : ℕ → Bool) (L ss : List ParseSymbol) (S : Finset ParseSymbol) (xs : List ℕ)
    (t : Table) (old : Finset ℕ) (p : Planes) (perm temp : Cache) (c : Config w),
      NativeSampledWholeLayer.Input σ w top src last frame N base cursor work journal mode (turn mode)
        a width side L ss S xs t old p perm temp c →
      NativeRetainSeparatedQueryLayer.Protection top last frame N cursor work journal a p
        (items mode side xs).length (pack t (items mode side xs)).1.length →
      Plan σ top frame last N cursor work journal a p b mode width side xs t L (observe c) →
      (∀x∈symbols mode S ss,x.spell.length < cap σ) →
      8*((publishCmd (turn mode)).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (η : ℕ → BitVec w) (pc : ℕ), c.pc=pc → At P pc (code mode pc) →
      let rs:=items mode side xs
      let trace:=visit p perm η (pack t rs).1 temp c.coinPos
      let side':=selected perm trace
      ∃ (cost names nodes root : ℕ) (L' : List ParseSymbol),
        cost ≤ NativeSampledWholeLayer.budget mode (turn mode) a width side side' xs t+
          ((publishCmd (turn mode)).emit.size+2)*(10*rs.length+20) ∧
        L <+: L' ∧ L'.length ≤ L.length+xs.length ∧ models (pack t rs).2 L' ∧ spells L' (pack t rs).1 (symbols mode S ss) ∧
        let d:=run P η c cost
        d.pc=endAt mode pc ∧ d.coinPos=trace.coins ∧
        cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
        (d.mem (frame+16)).toNat=journal+trace.log.length ∧ TemporarySideJournal.logAt journal trace.log (observe d).mem ∧
        rowAt (observe d).mem b.D b.row (row (turn mode) work a.C rs.length root) ∧
        (d.mem 62).toNat=rowAddress b.D b.row ∧ (d.mem 63).toNat=frame ∧ (d.mem 6).toNat=top+names+nodes ∧
        optionPlaced a.B a.R (top+names+nodes) (observe d) 50 (pack t rs).2 ∧
        wordsAt (observe d).mem b.nextSource (source (spelling L') side' (pack t rs).1) ∧
        widthPlane b.widthBase (observe d).mem L' ∧
        (d.mem 57).toNat=b.nextSource+3*rs.length ∧ (d.mem 58).toNat=b.nextSource ∧
        (d.mem 59).toNat=b.nextLimit ∧ (d.mem 60).toNat=b.nextLimit ∧
        d.input=c.input ∧ d.output=c.output ∧
        (∀i < cost,¬IsCompleted P (run P η c i)) ∧ ∀i ≤ cost,usedCells (run P η c i)≤usedCells c+cost
end DynApproxIdx.Main.NativeRunAndPublishQueryLayer


