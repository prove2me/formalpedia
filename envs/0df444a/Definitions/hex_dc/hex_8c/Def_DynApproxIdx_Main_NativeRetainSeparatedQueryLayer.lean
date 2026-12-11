-- Prove2me | Definitions.hex_dc.hex_8c.Def_DynApproxIdx_Main_NativeRetainSeparatedQueryLayer
-- name    : DynApproxIdx_Main_NativeRetainSeparatedQueryLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:10:52.428833+00:00
-- url     : https://prove2.me/theorems/dc8ca72d-3f4e-5fb6-bcd4-fff194da1977
-- title:
--   Keep sampled query bits in a separate physical plane
-- statement:
--   The verified whole-pattern build preserves its named rows and side plane even when the sampler uses the lower physical work arena.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f1.hex_59.Def_DynApproxIdx_Main_NativeSampledWholeLayer

namespace DynApproxIdx.Main.NativeRetainSeparatedQueryLayer
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table count orderOps)
open NumericParsePass (models spells pack)
open MeasuredSequence (splice)
open NativeNumericFormation (Pass items wordsAt)
open NativeNumericBatch (wordCharge)
open NativeInternedParsePass (Before After symbols spans)
open NativeReplacementTree (namedRows build bitPlane)
open NativeMeasuredSplice (Arena Result)
open NativeCompiledParseEdit (allocated)
open TemporarySideJournal (Planes)
open NativeAllQuerySides (visit Final)
open NativeLazyParseSide (Cache cached)
open SignatureArena (observe optionPlaced)

open NativeSampledWholeLayer

def BandApart (a b c d : ℕ) := b ≤ c ∨ d ≤ a

structure Protection (top last frame N cursor work journal : ℕ) (a : Arena) (p : Planes) (rows ids : ℕ) : Prop where
  placed : let q:=last-6*rows
    128 ≤ q ∧ a.jobs+a.limit ≤ q ∧ last ≤ frame ∧ top ≤ q
  isolated : let q:=last-6*rows
    BandApart q last cursor (cursor+3*ids) ∧ BandApart q last work (work+N) ∧
    BandApart q last journal (journal+2*ids) ∧ BandApart q last p.querySide (p.querySide+N) ∧
    BandApart q last p.queryFlag (p.queryFlag+N)
  work : work+N ≤ top ∨ a.jobs+a.limit ≤ work

def Protected (top allocated q last frame N cursor work journal : ℕ) (a : Arena) (p : Planes) (ids j : ℕ) :=
  128 ≤ j ∧ (j < top ∨ top+allocated ≤ j) ∧ (j < q ∨ last ≤ j) ∧
  (j<cursor ∨ cursor+3*ids ≤ j) ∧ (j<work ∨ work+N ≤ j) ∧
  (j<journal ∨ journal+2*ids ≤ j) ∧
  (j < p.querySide ∨ p.querySide+N ≤ j) ∧ (j < p.queryFlag ∨ p.queryFlag+N ≤ j) ∧
  (j < frame+4 ∨ frame+17 ≤ j) ∧ (j < top+allocated ∨ a.jobs+a.limit ≤ j)

def Spec : Prop :=
  ∀ (σ w top src last frame N base cursor work journal : ℕ) (mode next : Pass) (a : Arena)
    (width : ℕ → ℕ) (side : ℕ → Bool) (L ss : List ParseSymbol) (S : Finset ParseSymbol) (xs : List ℕ) (t : Table)
    (old : Finset ℕ) (p : Planes) (perm temp : Cache) (c : Config w),
      Input σ w top src last frame N base cursor work journal mode next a width side L ss S xs t old p perm temp c →
      Protection top last frame N cursor work journal a p
        (items mode side xs).length (pack t (items mode side xs)).1.length →
      ∀ (P : Program) (η : ℕ → BitVec w) (pc : ℕ), c.pc=pc → At P pc (code mode next pc) →
      let rs:=items mode side xs
      let trace:=visit p perm η (pack t rs).1 temp c.coinPos
      let side':=selected perm trace
      let tree:=splice orderOps none 0 0 (build width side' (namedRows t rs))
      ∃ (cost names nodes : ℕ) (done : Finset ℕ) (L' : List ParseSymbol),
        cost ≤ budget mode next a width side side' xs t ∧ names ≤ wordCharge (count t+xs.length)*xs.length ∧
        nodes ≤ allocated none 0 0 width side' (namedRows t rs) ∧ old⊆done ∧ L <+: L' ∧ L'.length≤L.length+xs.length ∧
        models (pack t rs).2 L' ∧ spells L' (pack t rs).1 (symbols mode S ss) ∧ spans width rs (symbols mode S ss) ∧
        let d:=run P η c cost
        d.pc=endAt mode next pc ∧ Result next a (top+names) nodes tree done (observe d) ∧
        (d.mem 63).toNat=frame ∧ optionPlaced a.B a.R (top+names+nodes) (observe d) (frame+4) (pack t rs).2 ∧
        d.coinPos=trace.coins ∧ cached d.mem p.persistentSide p.persistentFlag N perm ∧
        cached d.mem p.querySide p.queryFlag N trace.cache ∧
        (d.mem (frame+16)).toNat=journal+trace.log.length ∧ TemporarySideJournal.logAt journal trace.log (observe d).mem ∧
        wordsAt (observe d).mem (last-6*rs.length) (NativeNumericBatch.named width t rs) ∧
        bitPlane work side' (observe d).mem (namedRows t rs) ∧
        (∀i,i < 4 → d.mem (frame+i)=c.mem (frame+i)) ∧
        (∀j,frame+17 ≤ j → d.mem j=c.mem j) ∧
        (∀j,Protected top names (last-6*rs.length) last frame N cursor work journal a p (pack t rs).1.length j → d.mem j=c.mem j) ∧ d.input=c.input ∧ d.output=c.output ∧
        (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,usedCells (run P η c j)≤usedCells c+cost
end DynApproxIdx.Main.NativeRetainSeparatedQueryLayer


