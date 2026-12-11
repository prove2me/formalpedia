-- Prove2me | Definitions.hex_65.hex_4e.Def_DynApproxIdx_Main_NativeRunFramedQueryDirectory
-- name    : DynApproxIdx_Main_NativeRunFramedQueryDirectory
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:24:07.64733+00:00
-- url     : https://prove2.me/theorems/654ea7bf-f93d-5549-808d-495f5f6a8890
-- title:
--   Execute the fixed-scale query directory with the per-row memory frame
-- statement:
--   The actual alternating loop establishes each successor invariant using the complete native write certificate.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_30.hex_f7.Def_DynApproxIdx_Main_NativeFramedQueryDirectoryStep

namespace DynApproxIdx.Main.NativeRunFramedQueryDirectory
open DynBrooks RangeTree.RAM
open NativeFramedQueryDirectoryStep (LayerReady LayerResult)
open NativeRunQueryDirectory (mode)
open FixedScaleQueryArena (frame)

def stage := NativeFramedQueryDirectoryStep.code
def code (pc : ℕ) := NativeRunQueryDirectory.code pc stage
def endAt (pc : ℕ) := NativeRunQueryDirectory.endAt pc stage
def rateAt (rate : ℕ) :=
  max ((NativeFramedQueryDirectoryStep.bind .runs).emit.size+2) ((NativeFramedQueryDirectoryStep.bind .pairs).emit.size+2)*22+
    rate+(NativeFramedQueryDirectoryStep.bump.emit.size+2)

structure Workflow {w : ℕ} (σ U H N depth rate : ℕ) (η : ℕ → BitVec w) (I : ℕ → Config w → Prop) : Prop where
  room : 256 ≤ U ∧ frame U H+32 < cap σ ∧ H < cap σ ∧ 2 ≤ w ∧
    8*(NativeQueryLevelRoute.prepare.degree+1)*Nat.clog 2 (σ+3) ≤ w
  counters : ∀j ≤ H,∀c,I j c →
    (c.mem 63).toNat=frame U H ∧ (c.mem (frame U H+24)).toNat=j ∧ (c.mem (frame U H+25)).toNat=H
  preserve : ∀j ≤ H,∀c d,I j c → d.input=c.input → d.output=c.output → d.coinPos=c.coinPos →
    (∀i,Outside 64 i → i∉NativeQueryLevelRoute.regs → d.mem i=c.mem i) → I j d
  ready : ∀j < H,∀c,I j c → NativeFramedQueryDirectoryStep.Ready σ U H N j depth rate (mode j) η c
  publish : ∀j < H,∀c,I j c → ∀ u v d (q : NativeFramedQueryDirectoryStep.Layer) names nodes root done L',
    NativeFramedQueryDirectoryStep.BoundLayout U H N j depth (mode j) (SignatureArena.observe c) (SignatureArena.observe u) →
    u.coinPos=c.coinPos → LayerReady σ (frame U H) N q (mode j) η u →
    LayerResult q (frame U H) N (mode j) η u v names nodes root done L' →
    (d.mem (frame U H+24)).toNat=j+1 →
    (∀i,Outside 64 i → i≠frame U H+24 → d.mem i=v.mem i) →
    d.coinPos=v.coinPos → d.input=c.input → d.output=c.output → I (j+1) d

def Spec : Prop :=
  ∀ (σ w U H N depth j pc rate : ℕ) (P : Program) (η : ℕ → BitVec w) (I : ℕ → Config w → Prop) (s : Config w),
    Workflow σ U H N depth rate η I → At P pc (code pc) → j ≤ H → I j s → s.pc=pc →
    ∃ (cost : ℕ),cost ≤ NativeRunQueryDirectory.allowance H j (rateAt rate) ∧ let d:=run P η s cost
      d.pc=endAt pc ∧ I H d ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀i<cost,¬IsCompleted P (run P η s i)) ∧ ∀i≤cost,usedCells (run P η s i)≤usedCells s+cost
end DynApproxIdx.Main.NativeRunFramedQueryDirectory


