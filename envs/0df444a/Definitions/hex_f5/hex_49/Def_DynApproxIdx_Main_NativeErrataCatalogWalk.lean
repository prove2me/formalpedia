-- Prove2me | Definitions.hex_f5.hex_49.Def_DynApproxIdx_Main_NativeErrataCatalogWalk
-- name    : DynApproxIdx_Main_NativeErrataCatalogWalk
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:23.435476+00:00
-- url     : https://prove2.me/theorems/f549c737-058b-5385-ab84-589a76b7a34b
-- title:
--   Traverse the complete physical static catalog handle log
-- statement:
--   The bounded RAM loop consumes every serialized subtree and singleton handle in order. It costs the sum of per-handle construction costs plus linear traversal overhead.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ea.hex_8d.Def_DynApproxIdx_Main_NativeErrataCatalogVisit

namespace DynApproxIdx.Main.NativeErrataCatalogWalk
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
    NativeErrataCatalogVisit.Input R frame table start bank queue i bs ids log job sub pivot (subCost job) (pivotCost job)
      I ((log.take i).flatMap handlesOf) u

def Spec : Prop :=
  (∀ (R frame table start bank queue : ℕ) (bs : List Item) (ids : List ℕ) (log : List Job)
    (sub pivot : Cmd) (subCost pivotCost : Job→ℕ) (I : List Piece→NatState→Prop) (s : NatState),
    Input R frame table start bank queue bs ids log sub pivot subCost pivotCost I s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ (log.map (budget subCost pivotCost)).sum+1 ∧
      BEval R (program sub pivot) s cost d ∧ layout frame queue table start bank log.length log.length d ∧
      I (log.flatMap handlesOf) d ∧ d.input=s.input ∧ d.output=s.output) ∧
  ∀ sub pivot,sub.room → pivot.room → (program sub pivot).room
end DynApproxIdx.Main.NativeErrataCatalogWalk


