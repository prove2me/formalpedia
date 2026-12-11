-- Prove2me | Definitions.hex_cc.hex_1a.Def_DynApproxIdx_Main_NativeErrataPackedCorrectedBank
-- name    : DynApproxIdx_Main_NativeErrataPackedCorrectedBank
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:44:55.791371+00:00
-- url     : https://prove2.me/theorems/cc1ac68a-b398-57b2-99da-1acf84adb88b
-- title:
--   Expose the complete corrected bucket table and its contiguous physical reference bank
-- statement:
--   The exact per-bucket postconditions produce the serialized weighted table and one packed descriptor pointer array, including zero-width buckets.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_8f.hex_ba.Def_DynApproxIdx_Main_NativeErrataBucketPass

namespace DynApproxIdx.Main.NativeErrataPackedCorrectedBank
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeErrataBucketPass (Materialized out written)
open NativeErrataDivergenceEntries (rowAt)
open NativeNumericFormation (wordsAt)
open WeightedGroups (Item mass)

def items (back edit : Bool) (ref : Key) (bs : List Item) (dbs : List (List Entry)) : List Item :=
  (List.range bs.length).map fun i=>(bs[i]!.1,(out back edit ref dbs i).length)

def references (rows count : ℕ) := (List.range count).map (rowAt rows)

def Spec : Prop :=
  ∀ (back edit : Bool) (frame table : ℕ) (h : Header) (bs : List Item) (ref : Key)
    (dbs : List (List Entry)) (s : NatState),dbs.length=bs.length →
    Materialized back edit frame table h bs ref dbs bs.length s →
    let corrected:=items back edit ref bs dbs
    let total:=mass corrected
    corrected.map Prod.fst=bs.map Prod.fst ∧ total=written back edit ref dbs bs.length ∧
    wordsAt s.mem table (NativeErrataBuckets.records h.links corrected) ∧
    wordsAt s.mem h.links (references h.rows total)
end DynApproxIdx.Main.NativeErrataPackedCorrectedBank


