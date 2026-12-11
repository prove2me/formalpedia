-- Prove2me | Definitions.hex_a5.hex_1b.Def_DynApproxIdx_Main_NativeRetainBridgedQueryLayer
-- name    : DynApproxIdx_Main_NativeRetainBridgedQueryLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:14:07.929954+00:00
-- url     : https://prove2.me/theorems/a51b0823-0411-51d1-8258-87b1ed64193e
-- title:
--   Preserve the measured layer and its exact surrounding words
-- statement:
--   The word RAM returns the measured layer, physical named descriptors, side image, journal, and both cache images after the mode-specific pass.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6c.hex_b6.Def_DynApproxIdx_Main_NativeRunBridgedQueryLayer

namespace DynApproxIdx.Main.NativeRetainBridgedQueryLayer
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table count orderOps)
open NumericParsePass (models spells pack)
open MeasuredSequence (splice)
open NativeNumericFormation (Pass items wordsAt)
open NativeNumericBatch (wordCharge named)
open NativeInternedParsePass (symbols spans)
open NativeReplacementTree (namedRows build bitPlane)
open NativeMeasuredSplice (Arena Enough Result)
open NativeCompiledParseEdit (allocated changed)
open TemporarySideJournal (Planes logAt)
open NativeLazyParseSide (Cache cached)
open SignatureArena (observe optionPlaced)
open NativeRunAndPublishQueryLayer (turn)
open NativeRunBridgedQueryLayer (sample InternKept BridgeKept code endAt budget)
open NativeMaterializeLayerSide (updates Unchanged)
open NativeAllQuerySides (Final)

structure Layout (top last f N cursor low high journal : ℕ) (a : Arena) (p : Planes) (rows ids : ℕ) : Prop where
  arena : Enough a ∧ 128 ≤ top ∧ top ≤ a.limit
  upper : a.jobs+a.limit ≤ last-6*rows ∧ last ≤ f ∧ a.jobs+a.limit ≤ high ∧ high+N ≤ last-6*rows
  lower : cursor+3*ids ≤ top ∧ low+N ≤ top ∧ journal+2*ids ≤ top ∧
    p.persistentSide+N ≤ top ∧ p.persistentFlag+N ≤ top ∧ p.querySide+N ≤ top ∧ p.queryFlag+N ≤ top
  floor : 128 ≤ p.persistentSide ∧ 128 ≤ p.persistentFlag ∧ 128 ≤ p.querySide ∧ 128 ≤ p.queryFlag ∧ 128 ≤ journal

def Protected (top names nodes last f cursor low high journal : ℕ) (a : Arena) (ids : List ℕ) (rows : ℕ)
    (trace : Final) (i : ℕ) :=
  InternKept top names (last-6*rows) last i ∧ Unchanged f cursor low journal ids trace i ∧
  BridgeKept high ids i ∧ i≠f+4 ∧ ¬changed a (top+names) (top+names+nodes) i

def Spec : Prop :=
  ∀ (σ w top src last f N base cursor low high journal : ℕ) (mode : Pass) (a : Arena)
    (width : ℕ → ℕ) (side : ℕ → Bool) (L ss : List ParseSymbol) (S : Finset ParseSymbol) (xs : List ℕ) (t : Table)
    (old : Finset ℕ) (p : Planes) (perm temp : Cache) (c : Config w) (P : Program) (η : ℕ → BitVec w) (pc : ℕ),
      NativeRunBridgedQueryLayer.Input σ top src last f N base cursor low high journal mode a width side L ss S xs t old p perm temp η c →
      let rs:=items mode side xs
      let ids:=(pack t rs).1
      Layout top last f N cursor low high journal a p rs.length ids.length →
      (∀i∈ids,i<N) →
      (∀nextSide : ℕ→Bool,top+wordCharge (count t+xs.length)*xs.length+
        allocated none 0 0 width nextSide (namedRows t rs) ≤ a.limit) →
      c.pc=pc → At P pc (code mode pc) →
      let trace:=updates (sample mode) p perm temp η ids c.coinPos
      let nextSide:=NativeMaterializeLayerSide.side (sample mode) perm trace
      let tree:=splice orderOps none 0 0 (build width nextSide (namedRows t rs))
      ∃ (cost names nodes : ℕ) (done : Finset ℕ) (L' : List ParseSymbol),
        cost ≤ budget mode a width side nextSide xs t ∧ names ≤ wordCharge (count t+xs.length)*xs.length ∧
        nodes ≤ allocated none 0 0 width nextSide (namedRows t rs) ∧ old⊆done ∧ L <+: L' ∧ L'.length≤L.length+xs.length ∧
        models (pack t rs).2 L' ∧ spells L' ids (symbols mode S ss) ∧ spans width rs (symbols mode S ss) ∧
        let d:=run P η c cost
        d.pc=endAt mode pc ∧ Result (turn mode) a (top+names) nodes tree done (observe d) ∧
        (d.mem 63).toNat=f ∧ optionPlaced a.B a.R (top+names+nodes) (observe d) (f+4) (pack t rs).2 ∧
        d.coinPos=trace.coins ∧ cached d.mem p.persistentSide p.persistentFlag N perm ∧
        cached d.mem p.querySide p.queryFlag N trace.cache ∧
        (d.mem (f+16)).toNat=journal+trace.log.length ∧ logAt journal trace.log (observe d).mem ∧
        wordsAt (observe d).mem (last-6*rs.length) (named width t rs) ∧
        bitPlane high nextSide (observe d).mem (namedRows t rs) ∧
        (∀i,i<4 → d.mem (f+i)=c.mem (f+i)) ∧ (∀j,f+17 ≤ j → d.mem j=c.mem j) ∧
        (∀i,Protected top names nodes last f cursor low high journal a ids rs.length trace i → d.mem i=c.mem i) ∧
        d.input=c.input ∧ d.output=c.output ∧
        (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,usedCells (run P η c j)≤usedCells c+cost
end DynApproxIdx.Main.NativeRetainBridgedQueryLayer


