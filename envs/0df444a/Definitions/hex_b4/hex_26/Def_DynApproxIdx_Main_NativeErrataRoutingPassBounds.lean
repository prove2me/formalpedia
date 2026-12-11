-- Prove2me | Definitions.hex_b4.hex_26.Def_DynApproxIdx_Main_NativeErrataRoutingPassBounds
-- name    : DynApproxIdx_Main_NativeErrataRoutingPassBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:50:29.466085+00:00
-- url     : https://prove2.me/theorems/b42609a9-9267-597c-ad58-e90456b7a226
-- title:
--   Bound all native depth and symbol routing passes
-- statement:
--   The calculated budgets are linear in task-log length and in the total weight of the visited handles. Each subtree population is charged at most logarithmically many times.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_c7.hex_2f.Def_DynApproxIdx_Main_NativeErrataRoutingWork

namespace DynApproxIdx.Main.NativeErrataRoutingPassBounds
open NativeErrataRoutingBuild (Job)
open NativeErrataRoutedWalkStart (root ordered)
open NativeErrataRoutingShape (Shape)
open NativePackedSymbolRouting (projection)
open WeightedGroups (Item mass)

def factor (stride : ℕ) := 3*(18*stride+64)+12
def depthBound (n h log : ℕ) := 307*log+26+17*(h+1)*n
def symbolBound (stride n h log : ℕ) := 419*log+28+(3+factor stride)*h*n+(3+2*factor stride)*n

def Spec : Prop :=
  ∀ (g n stride : ℕ) (bs : List Item) (trace : List Job),
    Shape (projection g n) bs (root g n bs).1 (root g n bs).2 → trace.Perm (ordered g n bs) →
    let h:=Nat.log 2 (mass bs)+1
    NativeErrataDepthHandlePass.work g n bs trace ≤ depthBound (mass bs) h trace.length ∧
    NativeErrataSymbolHandlePass.work g n stride bs trace ≤ symbolBound stride (mass bs) h trace.length
end DynApproxIdx.Main.NativeErrataRoutingPassBounds


