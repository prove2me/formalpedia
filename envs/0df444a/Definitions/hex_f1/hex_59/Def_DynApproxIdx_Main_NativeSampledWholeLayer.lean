-- Prove2me | Definitions.hex_f1.hex_59.Def_DynApproxIdx_Main_NativeSampledWholeLayer
-- name    : DynApproxIdx_Main_NativeSampledWholeLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:23:40.182069+00:00
-- url     : https://prove2.me/theorems/f159c1ec-c002-5b6e-831c-ab99abc98df7
-- title:
--   Run one complete sampled pattern layer on the word RAM
-- statement:
--   One physical fragment interns the next pattern symbols, resolves their side bits from the actual tape, and constructs their measured tree and companion.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_28.hex_ac.Def_DynApproxIdx_Main_NativeConstructSampledLayer
import Definitions.hex_a4.hex_12.Def_DynApproxIdx_Main_NativeRunQuerySidePackets

namespace DynApproxIdx.Main.NativeSampledWholeLayer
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

def sampleAt (mode : Pass) (pc : ℕ) := pc+(NativeInternedParsePass.program mode).emit.size
def treeAt (mode : Pass) (pc : ℕ) := NativeRunQuerySidePackets.endAt (sampleAt mode pc)
def endAt (mode next : Pass) (pc : ℕ) := treeAt mode pc+(NativeConstructSampledLayer.program next).emit.size
def code (mode next : Pass) (pc : ℕ) : Program :=
  (NativeInternedParsePass.program mode).emit.code pc ++
    NativeRunQuerySidePackets.code (sampleAt mode pc) ++ (NativeConstructSampledLayer.program next).emit.code (treeAt mode pc)
def selected (perm : Cache) (trace : Final) (i : ℕ) := ((perm i).or (trace.cache i)).getD false
def budget (mode next : Pass) (a : Arena) (width : ℕ → ℕ) (side nextSide : ℕ → Bool) (xs : List ℕ) (t : Table) :=
  ((NativeInternedParsePass.program mode).emit.size+2)*NativeInternedParsePass.work (count t+xs.length) xs.length+
    NativeRunQuerySidePackets.budget (pack t (items mode side xs)).1.length+
    NativeConstructSampledLayer.budget next a width nextSide (namedRows t (items mode side xs))

structure Input (σ w top src last frame N base cursor work journal : ℕ) (mode next : Pass) (a : Arena)
    (width : ℕ → ℕ) (side : ℕ → Bool) (L ss : List ParseSymbol) (S : Finset ParseSymbol) (xs : List ℕ) (t : Table)
    (old : Finset ℕ) (p : Planes) (perm temp : Cache) (c : Config w) : Prop where
  word : 0 < w
  before : Before (cap σ) a.B top src last width side xs t (observe c)
  names : models t L ∧ spells L xs ss ∧ ∀i x,L[i]?=some x → width i=x.spell.length
  partition : mode=Pass.pairs → ∀i x,L[i]?=some x → (side i=true ↔ x∈S)
  widths : 8*((NativeInternedParsePass.program mode).degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
    8*((NativeConstructSampledLayer.program next).degree+1)*Nat.clog 2 (σ+3) ≤ w
  prepare : ∀ (u : Config w) (used : ℕ),
    After (cap σ) a.B top last width side mode xs t used (observe u) →
    (∀j,Outside 64 j → j∉NativeInternedParsePass.registers → (j < top ∨ top+used ≤ j) →
      (j < (u.mem 61).toNat ∨ last ≤ j) → u.mem j=c.mem j) →
    NativeRunQuerySidePackets.Ready σ frame N base (u.mem 61).toNat cursor work journal
      (pack t (items mode side xs)).1 p perm temp u
  construct : ∀ (u v : Config w) (used : ℕ) (nextSide : ℕ → Bool),
    After (cap σ) a.B top last width side mode xs t used (observe u) →
    (v.mem 63).toNat=frame →
    NativeQuerySideControl.saved.map (observe v).mem=NativeQuerySideControl.saved.map (observe u).mem →
    bitPlane work nextSide (observe v).mem (namedRows t (items mode side xs)) →
    (∀j,128 ≤ j → (j < cursor ∨ cursor+3*(pack t (items mode side xs)).1.length ≤ j) →
      (∀i∈(pack t (items mode side xs)).1,j≠work+i) → (j < journal ∨ journal+2*(pack t (items mode side xs)).1.length ≤ j) →
      (j < p.querySide ∨ p.querySide+N ≤ j) → (j < p.queryFlag ∨ p.queryFlag+N ≤ j) →
      (j < frame+6 ∨ frame+10 ≤ j) → j≠frame+16 → v.mem j=u.mem j) →
    NativeConstructSampledLayer.Input σ w (top+used) (u.mem 61).toNat last frame work next a width nextSide
      (namedRows t (items mode side xs)) (pack t (items mode side xs)).2 old v
  idRange : ∀j∈(pack t (items mode side xs)).1,j<N
  retained : (128 ≤ p.persistentSide ∧ 128 ≤ p.persistentFlag ∧ 128 ≤ p.querySide ∧ 128 ≤ p.queryFlag ∧ 128 ≤ journal) ∧
    (p.persistentSide+N ≤ top ∨ a.jobs+a.limit ≤ p.persistentSide) ∧ (p.persistentFlag+N ≤ top ∨ a.jobs+a.limit ≤ p.persistentFlag) ∧
    (p.querySide+N ≤ top ∨ a.jobs+a.limit ≤ p.querySide) ∧ (p.queryFlag+N ≤ top ∨ a.jobs+a.limit ≤ p.queryFlag) ∧
    (journal+2*(pack t (items mode side xs)).1.length ≤ top ∨ a.jobs+a.limit ≤ journal) ∧
    (frame+4 < p.persistentSide ∨ p.persistentSide+N ≤ frame+4) ∧ (frame+4 < p.persistentFlag ∨ p.persistentFlag+N ≤ frame+4) ∧
    (frame+4 < p.querySide ∨ p.querySide+N ≤ frame+4) ∧ (frame+4 < p.queryFlag ∨ p.queryFlag+N ≤ frame+4) ∧
    (frame+4 < journal ∨ journal+2*(pack t (items mode side xs)).1.length ≤ frame+4)

def Spec : Prop :=
  ∀ (σ w top src last frame N base cursor work journal : ℕ) (mode next : Pass) (a : Arena)
    (width : ℕ → ℕ) (side : ℕ → Bool) (L ss : List ParseSymbol) (S : Finset ParseSymbol) (xs : List ℕ) (t : Table)
    (old : Finset ℕ) (p : Planes) (perm temp : Cache) (c : Config w),
      Input σ w top src last frame N base cursor work journal mode next a width side L ss S xs t old p perm temp c →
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
        d.input=c.input ∧ d.output=c.output ∧
        (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,usedCells (run P η c j)≤usedCells c+cost
end DynApproxIdx.Main.NativeSampledWholeLayer


