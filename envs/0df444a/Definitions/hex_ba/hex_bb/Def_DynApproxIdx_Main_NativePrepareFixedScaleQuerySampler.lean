-- Prove2me | Definitions.hex_ba.hex_bb.Def_DynApproxIdx_Main_NativePrepareFixedScaleQuerySampler
-- name    : DynApproxIdx_Main_NativePrepareFixedScaleQuerySampler
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:33:34.19858+00:00
-- url     : https://prove2.me/theorems/babb9c77-7700-5a8d-a12c-65b8308aa287
-- title:
--   Prepare the fixed-scale sampler from the emitted native descriptors
-- statement:
--   The actual interner output supplies the descriptor locations, held controls, disjoint cache planes and sampler bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_60.hex_9f.Def_DynApproxIdx_Main_NativeRunFramedQueryLayer
import Definitions.hex_cb.hex_bf.Def_DynApproxIdx_Main_NativeReadyFixedScaleSampler
import Definitions.hex_0e.hex_37.Def_DynApproxIdx_Main_NativeBridgedDirectoryStep
import Definitions.hex_fc.hex_10.Def_DynApproxIdx_Main_NativeInternedPassProvenance

namespace DynApproxIdx.Main.NativePrepareFixedScaleQuerySampler
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table count)
open NativeNumericFormation (items Pass wordsAt)
open NativeNumericBatch (wordCharge)
open NumericParsePass (pack)
open NativeLazyParseSide (Cache cached)
open NativeInternedParsePass (After)
open NativeRunFramedQueryLayer (sample InternKept)
open NativeBindBridgedQueryLayout (high buffers rawEnd)
open FixedScaleQueryArena (planes limit frame journal top packets work)
open SignatureArena (observe)

structure Input {w : ℕ} (σ B U H N j lo logPtr : ℕ) (mode : Pass) (width : ℕ→ℕ)
    (side : ℕ→Bool) (xs : List ℕ) (t : Table) (perm temp : Cache) (c : Config w) : Prop where
  size : 256 ≤ U ∧ 16*(H+1)*N ≤ U ∧ j ≤ H ∧ frame U H+32 < cap σ
  source : top U H ≤ lo ∧ lo+wordCharge (count t+xs.length)*xs.length ≤ limit U H
  measured : let ids:=(pack t (items mode side xs)).1
    6*ids.length ≤ U ∧ ids.length ≤ N ∧ ∀id∈ids,id < N
  journalAt : journal U H ≤ logPtr ∧ logPtr+2*(pack t (items mode side xs)).1.length ≤ top U H
  word : NativeReadyFixedScaleSampler.bits σ w ∧
    8*((NativeMaterializeLayerSide.bridge (sample mode)).degree+1)*Nat.clog 2 (σ+3) ≤ w
  controls : let f:=frame U H
    let p:=planes U H N j (j/2)
    (c.mem 63).toNat=f ∧ (c.mem f).toNat=high U H N j ∧ (c.mem (f+15)).toNat=work U N j ∧
    (c.mem (f+16)).toNat=logPtr ∧
    wordsAt (observe c).mem (f+10) (NativeRunQuerySidePackets.values p (packets U N H) (work U N j) logPtr)
  caches : let p:=planes U H N j (j/2)
    cached c.mem p.persistentSide p.persistentFlag N perm ∧ cached c.mem p.querySide p.queryFlag N temp

def Spec : Prop :=
  ∀ (σ w B U H N j lo logPtr : ℕ) (mode : Pass) (width : ℕ→ℕ) (side : ℕ→Bool) (xs : List ℕ)
    (t : Table) (perm temp : Cache) (η : ℕ→BitVec w) (c : Config w),
      Input σ B U H N j lo logPtr mode width side xs t perm temp c →
      let f:=frame U H
      let last:=rawEnd U H mode
      let p:=planes U H N j (j/2)
      let ids:=(pack t (items mode side xs)).1
      ∀ (u : Config w) (used : ℕ),
      After (cap σ) B lo last width side mode xs t used (observe u) →
      used ≤ wordCharge (count t+xs.length)*xs.length →
      (∀i,InternKept lo used (u.mem 61).toNat last i → u.mem i=c.mem i) →
      NativeMaterializeLayerSide.Input σ f N (journal U H) (u.mem 61).toNat (packets U N H) (work U N j)
        (high U H N j) logPtr (sample mode) ids p perm temp η u
end DynApproxIdx.Main.NativePrepareFixedScaleQuerySampler


