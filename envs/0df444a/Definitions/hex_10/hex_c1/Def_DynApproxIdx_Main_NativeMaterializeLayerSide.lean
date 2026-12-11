-- Prove2me | Definitions.hex_10.hex_c1.Def_DynApproxIdx_Main_NativeMaterializeLayerSide
-- name    : DynApproxIdx_Main_NativeMaterializeLayerSide
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:58:04.470799+00:00
-- url     : https://prove2.me/theorems/10c1eadd-7a48-5a5b-b186-476c564aad7a
-- title:
--   Materialize the correct physical side plane for each query layer
-- statement:
--   Pair rows receive the actual sampled bits, while run rows receive zero flags and consume no random words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a8.hex_47.Def_DynApproxIdx_Main_NativeBridgeQuerySidePlane

namespace DynApproxIdx.Main.NativeMaterializeLayerSide
open DynBrooks RangeTree.RAM
open TemporarySideJournal (Planes logAt observe)
open NativeLazyParseSide (Cache cached)
open NativeAllQuerySides (Final visit)
open NativeSampledWholeLayer (selected)
open NativeQuerySideControl (saved)
open NativePatchRelay (bit)

def sampledCode (copy : Bool) (pc : ℕ) : Program := if copy then NativeRunQuerySidePackets.code pc else []
def bridgeAt (copy : Bool) (pc : ℕ) := if copy then NativeRunQuerySidePackets.endAt pc else pc
def bridge (copy : Bool) := NativeBridgeQuerySidePlane.program copy
def code (copy : Bool) (pc : ℕ) := sampledCode copy pc ++ (bridge copy).emit.code (bridgeAt copy pc)
def endAt (copy : Bool) (pc : ℕ) := bridgeAt copy pc+(bridge copy).emit.size
def allowance (copy : Bool) (n : ℕ) :=
  (if copy then NativeRunQuerySidePackets.budget n else 0)+((bridge copy).emit.size+2)*(5*n+5)

def updates {w : ℕ} (copy : Bool) (p : Planes) (perm temp : Cache) (η : ℕ→BitVec w) (ids : List ℕ) (coin : ℕ) : Final :=
  if copy then visit p perm η ids temp coin else ⟨temp,coin,[]⟩
def side (copy : Bool) (perm : Cache) (trace : Final) : ℕ→Bool := if copy then selected perm trace else fun _=>false

def Unchanged (f cursor low journal : ℕ) (ids : List ℕ) (trace : Final) (i : ℕ) :=
  128 ≤ i ∧ (i < cursor ∨ cursor+3*ids.length ≤ i) ∧ (∀j∈ids,i≠low+j) ∧
  (i < journal ∨ journal+trace.log.length ≤ i) ∧ i∉trace.log ∧ (i < f+6 ∨ f+10 ≤ i) ∧ i≠f+16

def SampleImage {w : ℕ} (copy : Bool) (f N cursor low journal : ℕ) (ids : List ℕ) (p : Planes) (perm temp : Cache)
    (η : ℕ→BitVec w) (c u : Config w) : Prop :=
  let trace := updates copy p perm temp η ids c.coinPos
  u.coinPos=trace.coins ∧ (u.mem 63).toNat=f ∧ cached u.mem p.persistentSide p.persistentFlag N perm ∧
  cached u.mem p.querySide p.queryFlag N trace.cache ∧
  (∀i∈ids,copy=true → (u.mem (low+i)).toNat=bit (side copy perm trace) i) ∧
  (u.mem (f+16)).toNat=journal+trace.log.length ∧ logAt journal trace.log (observe u).mem ∧
  saved.map (observe u).mem=saved.map (observe c).mem ∧ u.input=c.input ∧ u.output=c.output ∧
  ∀i,Unchanged f cursor low journal ids trace i → u.mem i=c.mem i

structure Input {w : ℕ} (σ f N base q cursor low high journal : ℕ) (copy : Bool) (ids : List ℕ)
    (p : Planes) (perm temp : Cache) (η : ℕ→BitVec w) (c : Config w) : Prop where
  start : (c.mem 63).toNat=f ∧ (c.mem (f+16)).toNat=journal
  caches : cached c.mem p.persistentSide p.persistentFlag N perm ∧ cached c.mem p.querySide p.queryFlag N temp
  sampled : copy=true → NativeRunQuerySidePackets.Ready σ f N base q cursor low journal ids p perm temp c
  bridge : ∀u,SampleImage copy f N cursor low journal ids p perm temp η c u →
    NativeBridgeQuerySidePlane.Input (cap σ) f q low high N copy ids
      (bit (side copy perm (updates copy p perm temp η ids c.coinPos))) (observe u)
  word : 8*((NativeMaterializeLayerSide.bridge copy).degree+1)*Nat.clog 2 (σ+3) ≤ w

def Spec : Prop :=
  (∀ (σ w f N base q cursor low high journal pc : ℕ) (copy : Bool) (ids : List ℕ) (p : Planes) (perm temp : Cache)
    (η : ℕ→BitVec w) (P : Program) (c : Config w), Input σ f N base q cursor low high journal copy ids p perm temp η c →
    c.pc=pc → At P pc (code copy pc) →
    ∃ (cost : ℕ) (u : Config w),cost ≤ allowance copy ids.length ∧
      SampleImage copy f N cursor low journal ids p perm temp η c u ∧ let d:=run P η c cost
      let trace:=updates copy p perm temp η ids c.coinPos
      d.pc=endAt copy pc ∧ d.coinPos=trace.coins ∧ (d.mem 63).toNat=f ∧ (d.mem 61).toNat=q ∧
      (d.mem 59).toNat=q+6*ids.length ∧
      (∀i∈ids,(d.mem (high+i)).toNat=bit (side copy perm trace) i) ∧
      (∀i,Outside 64 i → i∉NativeBridgeQuerySidePlane.regs → (∀j∈ids,i≠high+j) → d.mem i=u.mem i) ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀i<cost,¬IsCompleted P (run P η c i)) ∧ ∀i≤cost,usedCells (run P η c i)≤usedCells c+cost) ∧
  ∀copy pc,pc+(code copy pc).length=endAt copy pc
end DynApproxIdx.Main.NativeMaterializeLayerSide


