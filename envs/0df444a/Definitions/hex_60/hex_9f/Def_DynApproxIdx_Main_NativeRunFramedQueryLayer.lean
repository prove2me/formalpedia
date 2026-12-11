-- Prove2me | Definitions.hex_60.hex_9f.Def_DynApproxIdx_Main_NativeRunFramedQueryLayer
-- name    : DynApproxIdx_Main_NativeRunFramedQueryLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:19:00.886922+00:00
-- url     : https://prove2.me/theorems/609f43bf-133b-5bfa-a9f1-b9a83a76ba60
-- title:
--   Run the actual query layer with accessible intermediate write certificates
-- statement:
--   The native interning pass, side materialization and measured constructor compose with facts about the actual post-interning memory and allocation count.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_10.hex_c1.Def_DynApproxIdx_Main_NativeMaterializeLayerSide
import Definitions.hex_d3.hex_cf.Def_DynApproxIdx_Main_NativeConstructQueryLayerFrame

namespace DynApproxIdx.Main.NativeRunFramedQueryLayer
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table count orderOps)
open NumericParsePass (models spells pack)
open MeasuredSequence (splice)
open NativeNumericFormation (Pass items wordsAt)
open NativeNumericBatch (wordCharge named)
open NativeInternedParsePass (Before After symbols spans)
open NativeReplacementTree (namedRows build bitPlane)
open NativeMeasuredSplice (Arena Result)
open NativeCompiledParseEdit (allocated changed)
open TemporarySideJournal (Planes)
open NativeLazyParseSide (Cache)
open SignatureArena (observe optionPlaced)
open NativeRunAndPublishQueryLayer (turn)

def sample : Pass → Bool | .runs => true | .pairs => false
def sampleAt (mode : Pass) (pc : ℕ) := pc+(NativeInternedParsePass.program mode).emit.size
def treeAt (mode : Pass) (pc : ℕ) := NativeMaterializeLayerSide.endAt (sample mode) (sampleAt mode pc)
def endAt (mode : Pass) (pc : ℕ) := treeAt mode pc+(NativeConstructSampledLayer.program (turn mode)).emit.size
def code (mode : Pass) (pc : ℕ) : Program :=
  (NativeInternedParsePass.program mode).emit.code pc ++
    (NativeMaterializeLayerSide.code (sample mode) (sampleAt mode pc) ++
      (NativeConstructSampledLayer.program (turn mode)).emit.code (treeAt mode pc))
def budget (mode : Pass) (a : Arena) (width : ℕ → ℕ) (side nextSide : ℕ → Bool) (xs : List ℕ) (t : Table) :=
  ((NativeInternedParsePass.program mode).emit.size+2)*NativeInternedParsePass.work (count t+xs.length) xs.length+
    NativeMaterializeLayerSide.allowance (sample mode) (pack t (items mode side xs)).1.length+
    NativeConstructSampledLayer.budget (turn mode) a width nextSide (namedRows t (items mode side xs))

def InternKept (top used q last i : ℕ) : Prop :=
  Outside 64 i ∧ i∉NativeInternedParsePass.registers ∧ (i < top ∨ top+used ≤ i) ∧ (i < q ∨ last ≤ i)
def BridgeKept (high : ℕ) (ids : List ℕ) (i : ℕ) : Prop :=
  Outside 64 i ∧ i∉NativeBridgeQuerySidePlane.regs ∧ (∀j∈ids,i≠high+j)

structure Input {w : ℕ} (σ top src last f N base cursor low high journal : ℕ) (mode : Pass) (a : Arena)
    (width : ℕ → ℕ) (side : ℕ → Bool) (L ss : List ParseSymbol) (S : Finset ParseSymbol) (xs : List ℕ) (t : Table)
    (old : Finset ℕ) (p : Planes) (perm temp : Cache) (η : ℕ→BitVec w) (c : Config w) : Prop where
  before : Before (cap σ) a.B top src last width side xs t (observe c)
  names : models t L ∧ spells L xs ss ∧ ∀i x,L[i]?=some x → width i=x.spell.length
  partition : mode=Pass.pairs → ∀i x,L[i]?=some x → (side i=true ↔ x∈S)
  widths : 8*((NativeInternedParsePass.program mode).degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
    8*((NativeConstructSampledLayer.program (turn mode)).degree+1)*Nat.clog 2 (σ+3) ≤ w
  prepare : ∀ (u : Config w) (used : ℕ),
    After (cap σ) a.B top last width side mode xs t used (observe u) →
    used ≤ wordCharge (count t+xs.length)*xs.length →
    u.coinPos=c.coinPos →
    (∀j,InternKept top used (u.mem 61).toNat last j → u.mem j=c.mem j) →
    NativeMaterializeLayerSide.Input σ f N base (u.mem 61).toNat cursor low high journal (sample mode)
      (pack t (items mode side xs)).1 p perm temp η u
  construct : ∀ (u g v : Config w) (used : ℕ),
    let rs:=items mode side xs
    let ids:=(pack t rs).1
    let trace:=NativeMaterializeLayerSide.updates (sample mode) p perm temp η ids u.coinPos
    let nextSide:=NativeMaterializeLayerSide.side (sample mode) perm trace
    After (cap σ) a.B top last width side mode xs t used (observe u) →
    used ≤ wordCharge (count t+xs.length)*xs.length →
    u.coinPos=c.coinPos →
    (∀j,InternKept top used (u.mem 61).toNat last j → u.mem j=c.mem j) →
    NativeMaterializeLayerSide.SampleImage (sample mode) f N cursor low journal ids p perm temp η u g →
    (v.mem 63).toNat=f → (v.mem 61).toNat=(u.mem 61).toNat → (v.mem 59).toNat=last →
    bitPlane high nextSide (observe v).mem (namedRows t rs) →
    (∀j,BridgeKept high ids j → v.mem j=g.mem j) →
    NativeConstructSampledLayer.Input σ w (top+used) (u.mem 61).toNat last f high (turn mode) a width nextSide
      (namedRows t rs) (pack t rs).2 old v

def Spec : Prop :=
  (∀ (σ w top src last f N base cursor low high journal : ℕ) (mode : Pass) (a : Arena)
    (width : ℕ → ℕ) (side : ℕ → Bool) (L ss : List ParseSymbol) (S : Finset ParseSymbol) (xs : List ℕ) (t : Table)
    (old : Finset ℕ) (p : Planes) (perm temp : Cache) (c : Config w) (P : Program) (η : ℕ → BitVec w) (pc : ℕ),
      Input σ top src last f N base cursor low high journal mode a width side L ss S xs t old p perm temp η c →
      c.pc=pc → At P pc (code mode pc) →
      let rs:=items mode side xs
      let ids:=(pack t rs).1
      let trace:=NativeMaterializeLayerSide.updates (sample mode) p perm temp η ids c.coinPos
      let nextSide:=NativeMaterializeLayerSide.side (sample mode) perm trace
      let tree:=splice orderOps none 0 0 (build width nextSide (namedRows t rs))
      ∃ (cost names nodes : ℕ) (u g v : Config w) (done : Finset ℕ) (L' : List ParseSymbol),
        cost ≤ budget mode a width side nextSide xs t ∧ names ≤ wordCharge (count t+xs.length)*xs.length ∧
        nodes ≤ allocated none 0 0 width nextSide (namedRows t rs) ∧ old⊆done ∧ L <+: L' ∧ L'.length≤L.length+xs.length ∧
        models (pack t rs).2 L' ∧ spells L' ids (symbols mode S ss) ∧ spans width rs (symbols mode S ss) ∧
        let d:=run P η c cost
        d.pc=endAt mode pc ∧ Result (turn mode) a (top+names) nodes tree done (observe d) ∧
        (d.mem 63).toNat=f ∧ optionPlaced a.B a.R (top+names+nodes) (observe d) (f+4) (pack t rs).2 ∧
        d.coinPos=trace.coins ∧
        After (cap σ) a.B top last width side mode xs t names (observe u) ∧ u.coinPos=c.coinPos ∧
        NativeMaterializeLayerSide.SampleImage (sample mode) f N cursor low journal ids p perm temp η u g ∧
        bitPlane high nextSide (observe v).mem (namedRows t rs) ∧
        (∀j,InternKept top names (u.mem 61).toNat last j → u.mem j=c.mem j) ∧
        (∀j,BridgeKept high ids j → v.mem j=g.mem j) ∧
        (∀j,128 ≤ j → j≠f+4 → ¬changed a (top+names) (top+names+nodes) j → d.mem j=v.mem j) ∧
        d.input=c.input ∧ d.output=c.output ∧
        (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,usedCells (run P η c j)≤usedCells c+cost) ∧
  ∀mode pc,pc+(code mode pc).length=endAt mode pc
end DynApproxIdx.Main.NativeRunFramedQueryLayer


