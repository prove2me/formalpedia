-- Prove2me | Definitions.hex_a4.hex_ad.Def_DynApproxIdx_Main_NativePackedTagRouting
-- name    : DynApproxIdx_Main_NativePackedTagRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:10:50.161291+00:00
-- url     : https://prove2.me/theorems/a4ad7a0b-c85d-5be0-80c5-8525a9030885
-- title:
--   Route materialized tags using a freshly initialized packed arena
-- statement:
--   The RAM initializes its routing header, writes dense ranks, sorts the tag vector, and builds the weighted routing image while preserving the majority fields.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f2.hex_53.Def_DynApproxIdx_Main_NativePackedRoutingHeader

namespace DynApproxIdx.Main.NativePackedTagRouting
open RangeTree.RAM
open NativePackedSymbolRouting (arenaEnd model layout tags ranks other projection buckets queue nodes)
open NativeNumericFormation (wordsAt)

def program := Cmd.seq NativePackedRoutingHeader.program
  (.seq NativePackedSymbolRouting.prepare (.seq NativeDenseRanks.program NativeBuildDepthRouting.program))

def Spec : Prop :=
  (∀ (σ g : ℕ) (ts : List ℕ) (s : NatState),
    let n:=ts.length
    let m:=model (cap σ) g ts
    128 ≤ g → 0 < n → arenaEnd g n < cap σ → s.mem 47=g → s.mem 9=n →
    wordsAt s.mem (tags g) ts → (∀ a∈ts,a < cap σ) →
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ),
      let keys:=NativeTagProjection.values ts order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ 26+6*n+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n ∧
      BEval (cap σ) program s cost d ∧
      (base=ranks g n ∨ base=other g n) ∧ d.mem (g+13)=base ∧ order.Perm (List.range n) ∧ wordsAt d.mem base order ∧
      NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=keys ∧
      wordsAt d.mem (buckets g n) (NativeErrataBuckets.records (projection g n) bs) ∧
      wordsAt d.mem (nodes g n) (NativeErrataRouting.image (nodes g n) (NativeErrataRoutingBuild.target bs)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      d.mem (g+20)=s.mem (g+20) ∧ d.mem (g+22)=s.mem (g+22) ∧ d.mem (g+24)=s.mem (g+24) ∧
      ∀ j,128 ≤ j → (j < g ∨ arenaEnd g n ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativePackedTagRouting


