-- Prove2me | Definitions.hex_a5.hex_30.Def_DynApproxIdx_Main_NativeReadyBridgedSide
-- name    : DynApproxIdx_Main_NativeReadyBridgedSide
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:14:07.057195+00:00
-- url     : https://prove2.me/theorems/a5303d8d-9ef6-5966-87de-91375824d412
-- title:
--   Derive the side transfer from real emitted query records
-- statement:
--   The physical packed descriptors and preserved control words supply the mode-specific side materialization directly.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_10.hex_c1.Def_DynApproxIdx_Main_NativeMaterializeLayerSide

namespace DynApproxIdx.Main.NativeReadyBridgedSide
open DynBrooks RangeTree.RAM
open TemporarySideJournal (Planes)
open NativeLazyParseSide (Cache cached)
open NativeSubstringPassInput (Handles)
open NativeMaterializeLayerSide (Input)

structure Layout (R f N q cursor low high journal : ℕ) (p : Planes) (ids : List ℕ) : Prop where
  fits : 128 ≤ low ∧ 128 ≤ high ∧ 128 ≤ q ∧ 128 ≤ f ∧ f+17 < R
  bands : low+N ≤ high ∧ high+N ≤ q ∧ q+6*ids.length ≤ f
  below : cursor+3*ids.length ≤ high ∧ journal+2*ids.length ≤ high ∧
    p.querySide+N ≤ high ∧ p.queryFlag+N ≤ high
  names : ∀id∈ids,id<N

def Spec : Prop :=
  (∀ (q : ℕ) (ids : List ℕ) (m : ℕ→ℕ),Handles m q ids → NativeScatterNamedPlane.records q ids m) ∧
  ∀ (σ w f N base q cursor low high journal : ℕ) (copy : Bool) (ids : List ℕ) (p : Planes) (perm temp : Cache)
    (η : ℕ→BitVec w) (c : Config w),Layout (cap σ) f N q cursor low high journal p ids →
    (c.mem 63).toNat=f → (c.mem f).toNat=high → (c.mem (f+15)).toNat=low →
    (c.mem (f+16)).toNat=journal → (c.mem 61).toNat=q → (c.mem 59).toNat=q+6*ids.length →
    Handles (TemporarySideJournal.observe c).mem q ids →
    cached c.mem p.persistentSide p.persistentFlag N perm → cached c.mem p.querySide p.queryFlag N temp →
    (copy=true → NativeRunQuerySidePackets.Ready σ f N base q cursor low journal ids p perm temp c) →
    8*((NativeMaterializeLayerSide.bridge copy).degree+1)*Nat.clog 2 (σ+3) ≤ w →
    Input σ f N base q cursor low high journal copy ids p perm temp η c
end DynApproxIdx.Main.NativeReadyBridgedSide


