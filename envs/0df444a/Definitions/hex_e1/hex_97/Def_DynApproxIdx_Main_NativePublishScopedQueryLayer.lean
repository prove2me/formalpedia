-- Prove2me | Definitions.hex_e1.hex_97.Def_DynApproxIdx_Main_NativePublishScopedQueryLayer
-- name    : DynApproxIdx_Main_NativePublishScopedQueryLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T07:59:17.063456+00:00
-- url     : https://prove2.me/theorems/e197d693-c2c3-58be-8a9f-a364830f6ab0
-- title:
--   Publish a query parse layer from the scoped layer contract
-- statement:
--   Under the scoped layer contract, one query parse layer is run, its measured row is published in the next directory row, and its source, width plane, caches and journal are left ready for the successor layer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a7.hex_f3.Def_DynApproxIdx_Main_NativePublishFramedQueryLayer
import Definitions.hex_52.hex_28.Def_DynApproxIdx_Main_NativeRunScopedQueryLayer
import Definitions.hex_04.hex_e1.Def_DynApproxIdx_Main_NativeTransportMeasuredResult

namespace DynApproxIdx.Main.NativePublishScopedQueryLayer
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

open NativeRunAndPublishQueryLayer (Plan Successor turn publishCmd half row)
open NativeRunFramedQueryLayer (sample)
open NativeMaterializeLayerSide (updates)
open NativeMeasuredSplice (Enough)

open NativePublishFramedQueryLayer (tailAt endAt code Preserved)

/-- Layer publication from the scoped layer contract. -/
def Spec : Prop :=
  (∀ (σ w top src last frame N base cursor low work journal : ℕ) (mode : Pass) (a : Arena) (b : Successor)
    (width : ℕ → ℕ) (side : ℕ → Bool) (L ss : List ParseSymbol) (S : Finset ParseSymbol) (xs : List ℕ)
    (t : Table) (old : Finset ℕ) (p : Planes) (perm temp : Cache) (c : Config w),
      ∀ (P : Program) (η : ℕ → BitVec w) (pc : ℕ),
      NativeRunScopedQueryLayer.Input σ top src last frame N base cursor low work journal
        mode a width side L ss S xs t old p perm temp η c →
      let rs:=items mode side xs
      let ids:=(pack t rs).1
      let trace:=updates (sample mode) p perm temp η ids c.coinPos
      NativeRetainFramedQueryLayer.Layout top last frame N cursor low work journal a p rs.length ids.length →
      (∀i∈ids,i<N) →
      (∀nextSide : ℕ→Bool,top+wordCharge (count t+xs.length)*xs.length+
        allocated none 0 0 width nextSide (namedRows t rs) ≤ a.limit) →
      Plan σ top frame last N cursor work journal a p b mode width side xs t L (observe c) →
      a.jobs ≤ b.widthBase →
      (∀i<L.length,∀names ≤ wordCharge (count t+xs.length)*xs.length,∀nodes,
        nodes ≤ allocated none 0 0 width (NativeMaterializeLayerSide.side (sample mode) perm trace) (namedRows t rs) →
        NativeRetainFramedQueryLayer.Protected top names nodes last frame cursor low work journal a ids rs.length trace (b.widthBase+i)) →
      (∀x∈symbols mode S ss,x.spell.length < cap σ) →
      8*((publishCmd (turn mode)).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      c.pc=pc → At P pc (code mode pc) →
      let side':=NativeMaterializeLayerSide.side (sample mode) perm trace
      let tree:=splice orderOps none 0 0 (build width side' (namedRows t rs))
      ∃ (cost names nodes root : ℕ) (done : Finset ℕ) (L' : List ParseSymbol),
        cost ≤ NativeRunFramedQueryLayer.budget mode a width side side' xs t+
          ((publishCmd (turn mode)).emit.size+2)*(10*rs.length+20) ∧
        L <+: L' ∧ L'.length ≤ L.length+xs.length ∧ models (pack t rs).2 L' ∧ spells L' (pack t rs).1 (symbols mode S ss) ∧
        let d:=run P η c cost
        d.pc=endAt mode pc ∧ d.coinPos=trace.coins ∧
        Result (turn mode) a (top+names) nodes tree done (observe d) ∧ (d.mem 54).toNat=root ∧
        cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
        (d.mem (frame+16)).toNat=journal+trace.log.length ∧ TemporarySideJournal.logAt journal trace.log (observe d).mem ∧
        rowAt (observe d).mem b.D b.row (row (turn mode) work a.C rs.length root) ∧
        (d.mem 62).toNat=rowAddress b.D b.row ∧ (d.mem 63).toNat=frame ∧ (d.mem 6).toNat=top+names+nodes ∧
        optionPlaced a.B a.R (top+names+nodes) (observe d) 50 (pack t rs).2 ∧
        wordsAt (observe d).mem b.nextSource (source (spelling L') side' (pack t rs).1) ∧
        widthPlane b.widthBase (observe d).mem L' ∧
        (d.mem 57).toNat=b.nextSource+3*rs.length ∧ (d.mem 58).toNat=b.nextSource ∧
        (d.mem 59).toNat=b.nextLimit ∧ (d.mem 60).toNat=b.nextLimit ∧
        (∀i,frame+22 ≤ i → d.mem i=c.mem i) ∧
        (∀i,Preserved top names nodes last frame cursor low work journal a b t rs trace i → d.mem i=c.mem i) ∧ d.input=c.input ∧ d.output=c.output ∧
        (∀i < cost,¬IsCompleted P (run P η c i)) ∧ ∀i ≤ cost,usedCells (run P η c i)≤usedCells c+cost) ∧
  ∀mode pc,pc+(code mode pc).length=endAt mode pc
end DynApproxIdx.Main.NativePublishScopedQueryLayer


