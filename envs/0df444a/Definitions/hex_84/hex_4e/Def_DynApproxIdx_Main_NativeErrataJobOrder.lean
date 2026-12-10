-- Prove2me | Definitions.hex_84.hex_4e.Def_DynApproxIdx_Main_NativeErrataJobOrder
-- name    : DynApproxIdx_Main_NativeErrataJobOrder
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:37:58.405149+00:00
-- url     : https://prove2.me/theorems/844eb69e-a040-5caf-8d4a-4f0ce59b007c
-- title:
--   Identify the exact packed preorder addresses of routing tasks
-- statement:
--   Job addresses are strictly increasing in recursive preorder, and the complete node image places them at four-word intervals. This gives a direct dense position for every task.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a5.hex_67.Def_DynApproxIdx_Main_NativeErrataRoutingLog

namespace DynApproxIdx.Main.NativeErrataJobOrder
open NativeErrataRoutingNode (Task)
open NativeErrataRoutingShape (Shape)
open NativeErrataRoutingBuild (Job)
open NativeErrataRoutingLog (jobs)
open WeightedGroups (Item Tree)

def center (job : Job) := job.1.node

def Spec : Prop :=
  (∀ (start : ℕ) (bs : List Item) (t : Task) (tree : Tree),Shape start bs t tree →
    (jobs t tree).Pairwise (fun a b=>center a<center b) ∧
    ∀ j∈jobs t tree,t.node ≤ j.1.node ∧ j.1.endAt ≤ t.endAt) ∧
  (∀ (start : ℕ) (bs : List Item) (t : Task) (tree : Tree),Shape start bs t tree →
    (jobs t tree).map center=List.range' t.node (2*t.count+1) 4) ∧
  ∀ (start : ℕ) (bs : List Item) (t : Task) (tree : Tree) (log : List Job),Shape start bs t tree →
    log.Perm (jobs t tree) → log.Pairwise (fun a b=>center a≤center b) → log=jobs t tree
end DynApproxIdx.Main.NativeErrataJobOrder


