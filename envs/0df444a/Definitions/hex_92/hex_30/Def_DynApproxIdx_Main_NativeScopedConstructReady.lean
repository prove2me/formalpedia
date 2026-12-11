-- Prove2me | Definitions.hex_92.hex_30.Def_DynApproxIdx_Main_NativeScopedConstructReady
-- name    : DynApproxIdx_Main_NativeScopedConstructReady
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:05:32.828904+00:00
-- url     : https://prove2.me/theorems/9230d2d9-9213-58a3-b25e-3f9abbc398f9
-- title:
--   Readiness of the tree construction in a scoped query layer
-- statement:
--   When the dictionary is scoped around the sampler gap, the sampler regions lie in that gap, the frame header and earlier records are in place and the shape bounds hold, the construction obligation of the scoped query layer is satisfied for every interning, sampling and bridging outcome.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_52.hex_28.Def_DynApproxIdx_Main_NativeRunScopedQueryLayer
import Definitions.hex_a3.hex_2c.Def_DynApproxIdx_Main_NativeQueryDictionaryScope
import Definitions.hex_09.hex_b2.Def_DynApproxIdx_Main_NativeTransportQueryMeasuredHealth

namespace DynApproxIdx.Main.NativeScopedConstructReady
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table count orderOps)
open NumericParsePass (models spells pack)
open NativeNumericFormation (Pass items wordsAt)
open NativeNumericBatch (wordCharge named)
open NativeInternedParsePass (After symbols spans)
open NativeReplacementTree (namedRows bitPlane entry)
open NativeOrderedLookup (below)
open NativeMeasuredSplice (Arena Enough Healthy rawMass)
open NativeCompiledParseEdit (allocated)
open TemporarySideJournal (Planes)
open NativeLazyParseSide (Cache)
open SignatureArena (observe optionPlaced)
open NativeRunAndPublishQueryLayer (turn)
open NativeRunFramedQueryLayer (sample InternKept BridgeKept)
open NativeInternedPassProvenance (Origin)

/-- Facts at the start of a scoped query layer that make its tree construction ready.
The dictionary at register 50 is scoped to `[128, perm)` and `[trans, ∞)`. The sampler's
packet cursor, side words, journal and temporary cache planes lie in the gap `[perm, trans)`.
The records of the earlier trees of the same mode lie in the transient arena `[trans, top)`. -/
structure Facts {w : ℕ} (σ top last f N cursor low high journal perm trans : ℕ) (mode : Pass) (a : Arena)
    (width : ℕ → ℕ) (side : ℕ → Bool) (xs : List ℕ) (t : Table) (old : Finset ℕ) (p : Planes)
    (c : Config w) : Prop where
  arena : a.R=cap σ ∧ Enough a ∧ 128 ≤ perm ∧ perm ≤ trans ∧ trans ≤ top
  capacity : ∀nextSide : ℕ→Bool,top+wordCharge (count t+xs.length)*xs.length+
    allocated none 0 0 width nextSide (namedRows t (items mode side xs)) ≤ a.limit
  buffer : a.jobs+a.limit ≤ high ∧ high+N ≤ last-6*(items mode side xs).length ∧
    6*(items mode side xs).length ≤ last ∧ last ≤ f ∧ f+17 < cap σ
  ids : ∀id∈(pack t (items mode side xs)).1,id<N
  sampler : let n:=(pack t (items mode side xs)).1.length
    perm ≤ cursor ∧ cursor+3*n ≤ trans ∧ perm ≤ low ∧ low+N ≤ trans ∧ perm ≤ journal ∧ journal+2*n ≤ trans ∧
    perm ≤ p.querySide ∧ p.querySide+N ≤ trans ∧ perm ≤ p.queryFlag ∧ p.queryFlag+N ≤ trans
  header : wordsAt (observe c).mem f [high,a.C,a.heightBound,a.jobs]
  values : ∀j∈[high,a.C,a.heightBound,a.jobs],j < cap σ
  scope : NativeQueryDictionaryScope.Image perm trans (observe c) 50 t
  health : Healthy (turn mode) a top (observe c).mem old
  records : ∀q∈old,trans ≤ q
  shape : let rs:=namedRows t (items mode side xs)
    rs.length+2 < cap σ ∧ 2*Nat.log 2 (rs.length+1) ≤ a.heightBound ∧
    ∀nextSide : ℕ→Bool,rawMass (rs.map (entry width nextSide)) < cap σ ∧ ∀r∈rs,below a.B (entry width nextSide r).1

def Spec : Prop :=
  ∀ (σ w top last f N cursor low high journal perm trans : ℕ) (mode : Pass) (a : Arena)
    (width : ℕ → ℕ) (side : ℕ → Bool) (L ss : List ParseSymbol) (S : Finset ParseSymbol) (xs : List ℕ) (t : Table)
    (old : Finset ℕ) (p : Planes) (perm₀ temp : Cache) (η : ℕ→BitVec w) (c : Config w),
    Facts σ top last f N cursor low high journal perm trans mode a width side xs t old p c →
    ∀ (u g v : Config w) (used : ℕ) (L' : List ParseSymbol),
    let rs:=items mode side xs
    let ids:=(pack t rs).1
    let trace:=NativeMaterializeLayerSide.updates (sample mode) p perm₀ temp η ids u.coinPos
    let nextSide:=NativeMaterializeLayerSide.side (sample mode) perm₀ trace
    After (cap σ) a.B top last width side mode xs t used (observe u) →
    used ≤ wordCharge (count t+xs.length)*xs.length →
    u.coinPos=c.coinPos →
    (∀j,InternKept top used (u.mem 61).toNat last j → u.mem j=c.mem j) →
    L <+: L' → L'.length≤L.length+xs.length → models (pack t rs).2 L' →
    spells L' ids (symbols mode S ss) → spans width rs (symbols mode S ss) →
    Origin top mode side xs t (observe c) (observe u) →
    NativeMaterializeLayerSide.SampleImage (sample mode) f N cursor low journal ids p perm₀ temp η u g →
    (v.mem 63).toNat=f → (v.mem 61).toNat=(u.mem 61).toNat → (v.mem 59).toNat=last →
    bitPlane high nextSide (observe v).mem (namedRows t rs) →
    (∀j,BridgeKept high ids j → v.mem j=g.mem j) →
    NativeConstructSampledLayer.Input σ w (top+used) (u.mem 61).toNat last f high (turn mode) a width nextSide
      (namedRows t rs) (pack t rs).2 old v
end DynApproxIdx.Main.NativeScopedConstructReady


