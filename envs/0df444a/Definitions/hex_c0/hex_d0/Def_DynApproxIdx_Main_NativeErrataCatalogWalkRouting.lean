-- Prove2me | Definitions.hex_c0.hex_d0.Def_DynApproxIdx_Main_NativeErrataCatalogWalkRouting
-- name    : DynApproxIdx_Main_NativeErrataCatalogWalkRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:39:22.004512+00:00
-- url     : https://prove2.me/theorems/c0d03c76-ecf4-534b-956b-c851c0819553
-- title:
--   Traverse the entire physical handle log with routing indices intact
-- statement:
--   Visits every subtree and singleton in the exact catalog order and exposes the native routing arguments needed for corrected or projected payloads.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bb.hex_a6.Def_DynApproxIdx_Main_NativeErrataCatalogVisitRouting

namespace DynApproxIdx.Main.NativeErrataCatalogWalkRouting
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeErrataCatalogVisit (visit layout)
open NativeErrataCatalogHandles (handlesOf)
open NativeErrataRoutingBuild (Job)
open WeightedGroups (Item)
open GroupRouting (Piece)

def program (sub pivot : Cmd) := Cmd.whileLt (reg 41) (reg 44) (visit sub pivot)

def budget (subCost pivotCost : Job→ℕ) (j : Job) := 42+subCost j+pivotCost j

structure Input (R frame table start bank queue : ℕ) (bs : List Item) (ids : List ℕ) (log : List Job)
    (sub pivot : Cmd) (subCost pivotCost : Job→ℕ) (I : List Piece→NatState→Prop) (s : NatState) : Prop where
  finite : log.length < R
  initialized : layout frame queue table start bank 0 log.length s
  valid : I [] s
  step : ∀ (i : ℕ) (job : Job) (u : NatState),log[i]?=some job →
    layout frame queue table start bank i log.length u → I ((log.take i).flatMap handlesOf) u →
    NativeErrataCatalogVisitRouting.Input R frame table start bank queue i bs ids log job sub pivot (subCost job) (pivotCost job)
      I ((log.take i).flatMap handlesOf) u

def Spec : Prop :=
  (∀ (R frame table start bank queue : ℕ) (bs : List Item) (ids : List ℕ) (log : List Job)
    (sub pivot : Cmd) (subCost pivotCost : Job→ℕ) (I : List Piece→NatState→Prop) (s : NatState),
    Input R frame table start bank queue bs ids log sub pivot subCost pivotCost I s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ (log.map (budget subCost pivotCost)).sum+1 ∧
      BEval R (program sub pivot) s cost d ∧ layout frame queue table start bank log.length log.length d ∧
      I (log.flatMap handlesOf) d ∧ d.input=s.input ∧ d.output=s.output) ∧
  ∀ sub pivot,sub.room → pivot.room → (program sub pivot).room
end DynApproxIdx.Main.NativeErrataCatalogWalkRouting


