-- Prove2me | Definitions.hex_d1.hex_52.Def_DynApproxIdx_Main_NativeQueryLayerPublicationFrame
-- name    : DynApproxIdx_Main_NativeQueryLayerPublicationFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:27:56.557719+00:00
-- url     : https://prove2.me/theorems/d1528e6d-c6a0-53ef-97e3-48e6f6ea2b3e
-- title:
--   Keep the query level controls through the sampled pass
-- statement:
--   One native sampled layer publishes the exact successor and keeps all control words past the publication frame.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b8.hex_ae.Def_DynApproxIdx_Main_NativeRunAndPublishQueryLayer

namespace DynApproxIdx.Main.NativeQueryLayerPublicationFrame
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

open NativeRunAndPublishQueryLayer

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
        (∀i,frame+22 ≤ i → d.mem i=c.mem i) ∧ d.input=c.input ∧ d.output=c.output ∧
        (∀i < cost,¬IsCompleted P (run P η c i)) ∧ ∀i ≤ cost,usedCells (run P η c i)≤usedCells c+cost
end DynApproxIdx.Main.NativeQueryLayerPublicationFrame


