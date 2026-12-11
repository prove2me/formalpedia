-- Prove2me | Definitions.hex_4b.hex_bf.Def_DynApproxIdx_Main_NativeErrataSymbolHandlePass
-- name    : DynApproxIdx_Main_NativeErrataSymbolHandlePass
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:54:47.40357+00:00
-- url     : https://prove2.me/theorems/4bbf8c48-6009-50b6-8c61-640b661965a7
-- title:
--   Stage all native children of a symbol routing
-- statement:
--   The physical program stages raw symbol groups for edit distance, all lower-budget tails, and same-budget tails from the singleton pivots.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_7b.hex_58.Def_DynApproxIdx_Main_NativeErrataDepthHandlePass
import Definitions.hex_e8.hex_0d.Def_DynApproxIdx_Main_NativeErrataStageTailHandle

namespace DynApproxIdx.Main.NativeErrataSymbolHandlePass
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativePackedSymbolRouting (buckets projection)
open NativeErrataRoutingBuild (Job data)
open NativeErrataRoutedWalkStart (ordered)
open NativeErrataCatalogVisit (layout)
open NativeErrataCatalogHandles (handlesOf)
open NativeErrataSubtreeRanks (width)
open NativeErrataCatalogWalkRouting (budget)
open NativeErrataDepthHandlePass (pivotWidth rewind)
open GroupRouting (Piece)
open WeightedGroups (Item)

def raw (stage : ℕ) := NativeErrataStageRawHandle.program stage
def tail (back : Bool) (stage : ℕ) := NativeErrataStageTailHandle.program back stage
def rawPass (edit : Bool) (stage : ℕ) :=
  if edit then Cmd.seq (NativeErrataCatalogWalkRouting.program (raw stage) (raw stage)) rewind else .skip

def program (back edit : Bool) (rawStage lowerStage sameStage : ℕ) := Cmd.seq NativeErrataRoutedWalkStart.program
  (.seq (rawPass edit rawStage)
    (.seq (NativeErrataCatalogWalkRouting.program (tail back lowerStage) (tail back lowerStage))
      (.seq rewind (NativeErrataCatalogWalkRouting.program .skip (tail back sameStage)))))

def rawCost (n : ℕ) := 3*n+44
def tailCost (stride n : ℕ) := (3*(18*stride+64)+12)*n+65
def work (g n stride : ℕ) (bs : List Item) (trace : List Job) :=
  10*trace.length+28+
    ((ordered g n bs).map (budget (fun j=>rawCost (width bs j.1)) (fun j=>rawCost (pivotWidth j)))).sum+
    ((ordered g n bs).map (budget (fun j=>tailCost stride (width bs j.1)) (fun j=>tailCost stride (pivotWidth j)))).sum+
    ((ordered g n bs).map (budget (fun _=>0) (fun j=>tailCost stride (pivotWidth j)))).sum

def Start (frame g n bank dest : ℕ) (bs : List Item) (u : NatState) :=
  layout frame dest (buckets g n) (projection g n) bank 0 (ordered g n bs).length u

def Finish (frame g n bank dest : ℕ) (bs : List Item) (u : NatState) :=
  layout frame dest (buckets g n) (projection g n) bank (ordered g n bs).length (ordered g n bs).length u

def pieces (g n : ℕ) (bs : List Item) := (ordered g n bs).flatMap handlesOf

structure Input (back edit : Bool) (R frame g n bank dest stride rawStage lowerStage sameStage : ℕ)
    (bs : List Item) (ids : List ℕ) (trace : List Job) (A : NatState→Prop) (I J K : List Piece→NatState→Prop) (s : NatState) : Prop where
  route : NativeErrataRoutedWalkStart.Input R frame g n bank dest bs trace s
  initial : ∀u,Start frame g n bank dest bs u → wordsAt u.mem dest (data (ordered g n bs)) →
    (∀j,128 ≤ j → (j < dest ∨ dest+3*trace.length ≤ j) → u.mem j=s.mem j) → A u
  rawWalk : edit=true → ∀u,Start frame g n bank dest bs u → A u →
    NativeErrataCatalogWalkRouting.Input R frame (buckets g n) (projection g n) bank dest bs ids (ordered g n bs)
      (raw rawStage) (raw rawStage) (fun j=>rawCost (width bs j.1)) (fun j=>rawCost (pivotWidth j)) I u
  rawReady : ∀u v,Finish frame g n bank dest bs u → I (pieces g n bs) u →
    Start frame g n bank dest bs v → (∀j,j≠41 → v.mem j=u.mem j) → A v
  lowerWalk : ∀v,Start frame g n bank dest bs v → A v →
    NativeErrataCatalogWalkRouting.Input R frame (buckets g n) (projection g n) bank dest bs ids (ordered g n bs)
      (tail back lowerStage) (tail back lowerStage) (fun j=>tailCost stride (width bs j.1)) (fun j=>tailCost stride (pivotWidth j)) J v
  sameWalk : ∀u v,Finish frame g n bank dest bs u → J (pieces g n bs) u →
    Start frame g n bank dest bs v → (∀j,j≠41 → v.mem j=u.mem j) →
    NativeErrataCatalogWalkRouting.Input R frame (buckets g n) (projection g n) bank dest bs ids (ordered g n bs)
      .skip (tail back sameStage) (fun _=>0) (fun j=>tailCost stride (pivotWidth j)) K v

def Spec : Prop :=
  (∀ (back edit : Bool) (R frame g n bank dest stride rawStage lowerStage sameStage : ℕ) (bs : List Item) (ids : List ℕ)
    (trace : List Job) (A : NatState→Prop) (I J K : List Piece→NatState→Prop) (s : NatState),
    Input back edit R frame g n bank dest stride rawStage lowerStage sameStage bs ids trace A I J K s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ work g n stride bs trace ∧ BEval R (program back edit rawStage lowerStage sameStage) s cost d ∧
      Finish frame g n bank dest bs d ∧ K (pieces g n bs) d ∧ d.input=s.input ∧ d.output=s.output) ∧
  ∀back edit rawStage lowerStage sameStage,(program back edit rawStage lowerStage sameStage).room
end DynApproxIdx.Main.NativeErrataSymbolHandlePass


