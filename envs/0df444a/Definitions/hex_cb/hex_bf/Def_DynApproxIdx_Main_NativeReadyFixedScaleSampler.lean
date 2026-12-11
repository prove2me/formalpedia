-- Prove2me | Definitions.hex_cb.hex_bf.Def_DynApproxIdx_Main_NativeReadyFixedScaleSampler
-- name    : DynApproxIdx_Main_NativeReadyFixedScaleSampler
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:18:55.460997+00:00
-- url     : https://prove2.me/theorems/cbbfd2f7-1ff5-5e0a-acfb-996f293b9d54
-- title:
--   Establish the native query sampler input in the fixed-scale bands
-- statement:
--   The actual fixed-scale packet, cache, journal and emitted descriptor ranges satisfy the sampler contract after its control loads.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a5.hex_30.Def_DynApproxIdx_Main_NativeReadyBridgedSide
import Definitions.hex_b5.hex_1a.Def_DynApproxIdx_Main_NativeBindBridgedQueryLayout

namespace DynApproxIdx.Main.NativeReadyFixedScaleSampler
open DynBrooks RangeTree.RAM
open TemporarySideJournal (observe)
open NativeLazyParseSide (Cache cached)
open NativeSubstringPassInput (Handles)
open NativeQuerySideControl (saved request)
open NativeNumericFormation (wordsAt Pass)
open FixedScaleQueryArena
open NativeBindBridgedQueryLayout (buffers rawEnd)

def bits (σ w : ℕ) :=
  16*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeQuerySideControl.prepare.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeQuerySideControl.finish.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativePermanentSidePackets.prepare.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(TemporarySideJournal.route.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeMaterializedQuerySide.save.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  8*(NativeReadSideBatch.advance.degree+1)*Nat.clog 2 (σ+3) ≤ w

structure Input {w : ℕ} (σ U H N j q logPtr : ℕ) (mode : Pass) (ids : List ℕ)
    (perm temp : Cache) (c : Config w) : Prop where
  size : 256 ≤ U ∧ 16*(H+1)*N ≤ U ∧ j ≤ H ∧ frame U H+32 < cap σ
  suffix : buffers U H mode ≤ q ∧ q+6*ids.length=rawEnd U H mode
  population : ids.length ≤ N ∧ ∀i∈ids,i < N
  journalAt : journal U H ≤ logPtr ∧ logPtr+2*ids.length ≤ top U H
  word : bits σ w
  registersAt : (c.mem 63).toNat=frame U H ∧ (c.mem 61).toNat=q ∧ (c.mem 59).toNat=rawEnd U H mode ∧
    (c.mem 6).toNat < cap σ ∧ (c.mem 50).toNat < cap σ
  arguments : let p:=planes U H N j (j/2)
    wordsAt (observe c).mem (frame U H+10) (NativeRunQuerySidePackets.values p (packets U N H) (work U N j) logPtr)
  source : Handles (observe c).mem q ids
  caches : let p:=planes U H N j (j/2)
    cached c.mem p.persistentSide p.persistentFlag N perm ∧ cached c.mem p.querySide p.queryFlag N temp

def Spec : Prop :=
  ∀ (σ w U H N j q logPtr : ℕ) (mode : Pass) (ids : List ℕ) (perm temp : Cache) (c : Config w),
    Input σ U H N j q logPtr mode ids perm temp c →
    let p:=planes U H N j (j/2)
    NativeRunQuerySidePackets.Ready σ (frame U H) N (journal U H) q (packets U N H) (work U N j) logPtr ids p perm temp c
end DynApproxIdx.Main.NativeReadyFixedScaleSampler


