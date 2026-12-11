-- Prove2me | Definitions.hex_db.hex_46.Def_DynApproxIdx_Main_NativeRunErrataRouteRecord
-- name    : DynApproxIdx_Main_NativeRunErrataRouteRecord
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:25:04.364591+00:00
-- url     : https://prove2.me/theorems/db463ed1-d6d1-5753-bd94-4e1aa2d6c5e2
-- title:
--   Route a search and bind its actual catalog record
-- statement:
--   The word RAM follows the weighted routing image and loads the precomputed record for the exact route into live registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_80.hex_72.Def_DynApproxIdx_Main_NativeErrataRouteRecord

namespace DynApproxIdx.Main.NativeRunErrataRouteRecord
open DynBrooks RangeTree.RAM
open WeightedGroups (Item mass build)
open GroupRouting (Route route)
open NativeErrataRouteRecord (Record slots row)
open NativeNumericFormation (wordsAt)
open NativeErrataRouting (image catalog stored answer)

def recordAt (pc : ℕ) := pc+18
def endAt (pc : ℕ) := recordAt pc+NativeErrataRouteRecord.program.emit.size
def code (pc : ℕ) : Program :=
  NativeErrataRouting.code 8 pc (recordAt pc)++NativeErrataRouteRecord.program.emit.code (recordAt pc)
def width := 8*(NativeErrataRouteRecord.program.degree+1)
def tree (xs : List Item) := build (Nat.log 2 (mass xs)+1) xs

structure Input {w : ℕ} (σ base dir key : ℕ) (xs : List Item) (records : Route→Record) (s : Config w) : Prop where
  treeWords : stored s.mem base (image base (tree xs))
  places : 128 ≤ base ∧ 128 ≤ dir ∧ base+4*(2*xs.length+1) < cap σ ∧ dir+5*(2*xs.length+1) < cap σ ∧
    base+(8*xs.length+4)<2^w
  weights : ∀x∈xs,0<x.2
  keys : 1<2^(w-1) ∧ (∀x∈xs,x.1<2^(w-1)) ∧ key<2^(w-1)
  arguments : s.mem 8=BitVec.ofNat w base ∧ s.mem 9=BitVec.ofNat w key ∧
    (s.mem 14).toNat=base ∧ (s.mem 15).toNat=dir ∧ (s.mem 63).toNat<cap σ
  layout : ∀i r,((catalog base id (tree xs)).map Prod.snd)[i]?=some r →
    wordsAt (SignatureArena.observe s).mem (row dir i) (records r).words ∧ ∀v∈(records r).words,v<cap σ
  word : width*Nat.clog 2 (σ+3) ≤ w

def Spec : Prop :=
  ∀ (σ w base dir key pc : ℕ) (xs : List Item) (records : Route→Record) (P : Program) (η : ℕ→BitVec w) (c : Config w),
    Input σ base dir key xs records c → c.pc=pc → At P pc (code pc) →
    ∃ (cost : ℕ),cost ≤ 13*(route key (tree xs)).steps+4+(NativeErrataRouteRecord.program.emit.size+2)*8 ∧
      let d:=run P η c cost
      d.pc=endAt pc ∧ slots.map (SignatureArena.observe d).mem=(records (route key (tree xs))).words ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀i,128 ≤ i → d.mem i=c.mem i) ∧
      (∀j<cost,¬IsCompleted P (run P η c j)) ∧ ∀j≤cost,(run P η c j).coinPos=c.coinPos
end DynApproxIdx.Main.NativeRunErrataRouteRecord


