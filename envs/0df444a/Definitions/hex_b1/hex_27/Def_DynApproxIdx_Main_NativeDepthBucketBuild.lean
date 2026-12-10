-- Prove2me | Definitions.hex_b1.hex_27.Def_DynApproxIdx_Main_NativeDepthBucketBuild
-- name    : DynApproxIdx_Main_NativeDepthBucketBuild
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:45:02.03348+00:00
-- url     : https://prove2.me/theorems/b12710fc-aa0e-5781-8f1c-021238d2857f
-- title:
--   Sort and build weighted depth buckets from materialized divergence tags
-- statement:
--   The fragment preserves the output order of catalog identifiers and writes the exact weighted buckets for their tag order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_5a.hex_1e.Def_DynApproxIdx_Main_NativeGroupNumericTags

namespace DynApproxIdx.Main.NativeDepthBucketBuild
open RangeTree.RAM
open NativeMergeCatalog NativeNumericFormation

def program := Cmd.seq NativeSortNumericTags.program NativeGroupNumericTags.program

structure Input (m : Model) (src dst a out bucket : ℕ) (tags ids : List ℕ) (s : NatState) : Prop where
  sorting : NativeSortNumericTags.Input m src dst a out tags ids s
  header : s.mem (m.g+33)=bucket
  headerKept : m.held (m.g+33) ∧ outside src ids.length (m.g+33) ∧ outside dst ids.length (m.g+33) ∧ outside out ids.length (m.g+33)
  bucketLow : 128 ≤ bucket
  bucketHigh : bucket+3*ids.length < m.R
  projectionSep : out+ids.length ≤ bucket ∨ bucket+3*ids.length ≤ out
  sourceSep : src+ids.length ≤ bucket ∨ bucket+3*ids.length ≤ src
  otherSep : dst+ids.length ≤ bucket ∨ bucket+3*ids.length ≤ dst

def Spec : Prop :=
  (∀ (m : Model) (src dst a out bucket : ℕ) (tags ids : List ℕ) (s : NatState),
    Input m src dst a out bucket tags ids s →
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ),
      let keys:=NativeTagProjection.values tags order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ 12+NativeSortCatalog.Rate m ids.length*Nat.clog 2 (max 1 ids.length)+18*ids.length ∧
      BEval m.R program s cost d ∧ (base=src ∨ base=dst) ∧ order.Perm ids ∧ wordsAt d.mem base order ∧
      NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=keys ∧
      wordsAt d.mem out keys ∧ wordsAt d.mem bucket (NativeErrataBuckets.records out bs) ∧ d.mem 3=bucket+3*bs.length ∧
      d.input=s.input ∧ d.output=s.output) ∧ program.room
end DynApproxIdx.Main.NativeDepthBucketBuild


