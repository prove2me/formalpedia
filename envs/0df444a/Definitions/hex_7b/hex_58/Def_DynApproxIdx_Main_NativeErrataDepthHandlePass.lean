-- Prove2me | Definitions.hex_7b.hex_58.Def_DynApproxIdx_Main_NativeErrataDepthHandlePass
-- name    : DynApproxIdx_Main_NativeErrataDepthHandlePass
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:50:53.735251+00:00
-- url     : https://prove2.me/theorems/7b5839fa-e748-596d-a202-326fc3d5814f
-- title:
--   Publish the original depth catalogs and stage their corrected children
-- statement:
--   The machine visits the exact packed depth handles in preorder, materializes original catalogs and lower-budget children, then stages the corrected payloads using the same handles.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_02.hex_0f.Def_DynApproxIdx_Main_NativeErrataRoutedWalkStart
import Definitions.hex_c0.hex_d0.Def_DynApproxIdx_Main_NativeErrataCatalogWalkRouting
import Definitions.hex_f3.hex_c9.Def_DynApproxIdx_Main_NativeErrataPublishRawHandle
import Definitions.hex_26.hex_f9.Def_DynApproxIdx_Main_NativeErrataStageCorrectedHandle

namespace DynApproxIdx.Main.NativeErrataDepthHandlePass
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativePackedSymbolRouting (buckets projection)
open NativeErrataRoutingBuild (Job data)
open NativeErrataRoutedWalkStart (ordered)
open NativeErrataCatalogVisit (layout)
open NativeErrataCatalogHandles (handlesOf)
open NativeErrataSubtreeRanks (width)
open NativeErrataCatalogWalkRouting (budget)
open GroupRouting (Piece)
open WeightedGroups (Item)

def raw (hold stage : ℕ) := NativeErrataPublishRawHandle.program hold stage
def corrected (stage : ℕ) (pivot : Bool) := NativeErrataStageCorrectedHandle.program stage pivot
def rewind := Cmd.set 41 0

def program (hold rawStage correctedStage : ℕ) := Cmd.seq NativeErrataRoutedWalkStart.program
  (.seq (NativeErrataCatalogWalkRouting.program (raw hold rawStage) (raw hold rawStage))
    (.seq rewind (NativeErrataCatalogWalkRouting.program (corrected correctedStage false) (corrected correctedStage true))))

def pivotWidth (j : Job) : ℕ :=
  match j.2 with
  | .empty => 0
  | .node _ b _ => b.2

def rawSubCost (bs : List Item) (j : Job) := 17*width bs j.1+63
def rawPivotCost (j : Job) := 17*pivotWidth j+63
def work (g n : ℕ) (bs : List Item) (trace : List Job) :=
  10*trace.length+26+
    ((ordered g n bs).map (budget (rawSubCost bs) rawPivotCost)).sum+
    ((ordered g n bs).map (budget (fun _=>46) (fun _=>41))).sum

structure Input (R frame g n bank dest hold rawStage correctedStage : ℕ)
    (bs : List Item) (ids : List ℕ) (trace : List Job) (I J : List Piece→NatState→Prop) (s : NatState) : Prop where
  route : NativeErrataRoutedWalkStart.Input R frame g n bank dest bs trace s
  rawPass : ∀u,layout frame dest (buckets g n) (projection g n) bank 0 (ordered g n bs).length u →
    wordsAt u.mem dest (data (ordered g n bs)) →
    (∀j,128 ≤ j → (j < dest ∨ dest+3*trace.length ≤ j) → u.mem j=s.mem j) →
    NativeErrataCatalogWalkRouting.Input R frame (buckets g n) (projection g n) bank dest bs ids (ordered g n bs)
      (raw hold rawStage) (raw hold rawStage) (rawSubCost bs) rawPivotCost I u
  correctedPass : ∀u v,layout frame dest (buckets g n) (projection g n) bank (ordered g n bs).length (ordered g n bs).length u →
    I ((ordered g n bs).flatMap handlesOf) u → layout frame dest (buckets g n) (projection g n) bank 0 (ordered g n bs).length v →
    (∀j,j≠41 → v.mem j=u.mem j) →
    NativeErrataCatalogWalkRouting.Input R frame (buckets g n) (projection g n) bank dest bs ids (ordered g n bs)
      (corrected correctedStage false) (corrected correctedStage true) (fun _=>46) (fun _=>41) J v

def Spec : Prop :=
  (∀ (R frame g n bank dest hold rawStage correctedStage : ℕ) (bs : List Item) (ids : List ℕ) (trace : List Job)
    (I J : List Piece→NatState→Prop) (s : NatState),Input R frame g n bank dest hold rawStage correctedStage bs ids trace I J s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ work g n bs trace ∧ BEval R (program hold rawStage correctedStage) s cost d ∧
      layout frame dest (buckets g n) (projection g n) bank (ordered g n bs).length (ordered g n bs).length d ∧
      J ((ordered g n bs).flatMap handlesOf) d ∧ d.input=s.input ∧ d.output=s.output) ∧
  ∀hold rawStage correctedStage,(program hold rawStage correctedStage).room
end DynApproxIdx.Main.NativeErrataDepthHandlePass


