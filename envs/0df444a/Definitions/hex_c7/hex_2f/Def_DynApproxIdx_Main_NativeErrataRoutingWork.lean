-- Prove2me | Definitions.hex_c7.hex_2f.Def_DynApproxIdx_Main_NativeErrataRoutingWork
-- name    : DynApproxIdx_Main_NativeErrataRoutingWork
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:49:00.499496+00:00
-- url     : https://prove2.me/theorems/c72f19b5-9a6e-51f0-bf9e-0dcec70adae5
-- title:
--   Bound the total physical routing span charge
-- statement:
--   The total subtree scan width is at most the initial population times the logarithmic construction depth, and the sum of pivot widths is exactly the population.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_4b.hex_bf.Def_DynApproxIdx_Main_NativeErrataSymbolHandlePass

namespace DynApproxIdx.Main.NativeErrataRoutingWork
open WeightedGroups (Item Tree mass contents build)
open NativeErrataSubtreeRanks (width)
open NativeErrataRoutingBuild (Job)
open NativeErrataRoutingLog (jobs)
open NativeErrataRoutedWalkStart (ordered root)
open NativeErrataRoutingShape (Shape)
open NativeErrataDepthHandlePass (pivotWidth)
open NativeErrataCatalogWalkRouting (budget)

def subtreeMass : Tree→ℕ
  | .empty => 0
  | .node a x b => mass (contents (.node a x b))+subtreeMass a+subtreeMass b

def Spec : Prop :=
  (∀ (fuel : ℕ) (bs : List Item),
    mass (contents (build fuel bs)) ≤ mass bs ∧ subtreeMass (build fuel bs) ≤ fuel*mass bs) ∧
  (∀ (g n : ℕ) (bs : List Item),
    Shape (NativePackedSymbolRouting.projection g n) bs (root g n bs).1 (root g n bs).2 →
    let log:=ordered g n bs
    (log.map (fun j=>width bs j.1)).sum ≤ (Nat.log 2 (mass bs)+1)*mass bs ∧ (log.map pivotWidth).sum=mass bs) ∧
  ∀ (bs : List Item) (log : List Job) (A B C D : ℕ),
    (log.map (budget (fun j=>A*width bs j.1+B) (fun j=>C*pivotWidth j+D))).sum =
      (42+B+D)*log.length+A*(log.map (fun j=>width bs j.1)).sum+C*(log.map pivotWidth).sum
end DynApproxIdx.Main.NativeErrataRoutingWork


