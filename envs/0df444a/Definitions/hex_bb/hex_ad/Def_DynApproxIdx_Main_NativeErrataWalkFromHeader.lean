-- Prove2me | Definitions.hex_bb.hex_ad.Def_DynApproxIdx_Main_NativeErrataWalkFromHeader
-- name    : DynApproxIdx_Main_NativeErrataWalkFromHeader
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:48:30.895271+00:00
-- url     : https://prove2.me/theorems/bbadb0a9-046c-5d76-b653-1281a2b5cd52
-- title:
--   Run a physical errata traversal from saved cursor fields
-- statement:
--   The native traversal loads its real routing table, rank bank, and job log before visiting each handle.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_c0.hex_d0.Def_DynApproxIdx_Main_NativeErrataCatalogWalkRouting

namespace DynApproxIdx.Main.NativeErrataWalkFromHeader
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeErrataCatalogVisit (cursorRegisters layout)
open NativeErrataCatalogHandles (handlesOf)
open NativeErrataRoutingBuild (Job)
open WeightedGroups (Item)
open GroupRouting (Piece)

def header (table start bank queue total : ℕ) := [table,queue,0,start,bank,total]
def init (offset : ℕ) := NativeErrataCallFrame.restore offset cursorRegisters
def program (offset : ℕ) (sub pivot : Cmd) := Cmd.seq (init offset) (NativeErrataCatalogWalkRouting.program sub pivot)

structure Input (R frame offset table start bank queue : ℕ) (bs : List Item) (ids : List ℕ)
    (log : List Job) (sub pivot : Cmd) (subCost pivotCost : Job→ℕ) (I : List Piece→NatState→Prop) (s : NatState) : Prop where
  limits : 128 ≤ frame ∧ frame+offset+6 < R
  frameReg : s.mem 63=frame
  configuration : wordsAt s.mem (frame+offset) (header table start bank queue log.length)
  values : ∀j∈header table start bank queue log.length,j<R
  step : ∀u,layout frame queue table start bank 0 log.length u →
    (∀j,128 ≤ j → u.mem j=s.mem j) →
    NativeErrataCatalogWalkRouting.Input R frame table start bank queue bs ids log sub pivot subCost pivotCost I u

def Spec : Prop :=
  (∀ (R frame offset table start bank queue : ℕ) (bs : List Item) (ids : List ℕ) (log : List Job)
    (sub pivot : Cmd) (subCost pivotCost : Job→ℕ) (I : List Piece→NatState→Prop) (s : NatState),
    Input R frame offset table start bank queue bs ids log sub pivot subCost pivotCost I s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ (log.map (NativeErrataCatalogWalkRouting.budget subCost pivotCost)).sum+7 ∧
      BEval R (program offset sub pivot) s cost d ∧ layout frame queue table start bank log.length log.length d ∧
      I (log.flatMap handlesOf) d ∧ d.input=s.input ∧ d.output=s.output) ∧
  ∀ offset sub pivot,sub.room → pivot.room → (program offset sub pivot).room
end DynApproxIdx.Main.NativeErrataWalkFromHeader


