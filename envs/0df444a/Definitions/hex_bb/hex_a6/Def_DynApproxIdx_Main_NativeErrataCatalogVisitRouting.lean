-- Prove2me | Definitions.hex_bb.hex_a6.Def_DynApproxIdx_Main_NativeErrataCatalogVisitRouting
-- name    : DynApproxIdx_Main_NativeErrataCatalogVisitRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:41.586546+00:00
-- url     : https://prove2.me/theorems/bba6c08e-32dc-5574-938f-df5823f5d13c
-- title:
--   Visit physical handles with the exact native routing controls available to their consumers
-- statement:
--   The callback receives the actual subtree coordinates and the actual singleton pivot index, so it can also address secondary corrected tables.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ea.hex_8d.Def_DynApproxIdx_Main_NativeErrataCatalogVisit

namespace DynApproxIdx.Main.NativeErrataCatalogVisitRouting
open RangeTree.RAM NativeErrataCatalogVisit
open NativeNumericFormation (wordsAt)
open NativeErrataSubtreeRanks (offset width)
open NativeErrataRoutingBuild (Job)
open NativeErrataRoutingShape (AtRank Shape)
open WeightedGroups (Item mass)
open GroupRouting (Piece)
open NativeErrataCatalogHandles (handlesOf)

structure Input (R frame table start bank logBase i : ℕ) (bs : List Item) (ids : List ℕ) (log : List Job)
    (job : Job) (sub pivot : Cmd) (subCost pivotCost : ℕ) (I : List Piece→NatState→Prop) (prior : List Piece)
    (s : NatState) : Prop where
  initial : layout frame logBase table start bank i log.length s
  saveFit : 128 ≤ frame ∧ frame+12 < R
  bankFrame : bank+ids.length ≤ frame ∨ frame+12 ≤ bank
  shape : Shape start bs job.1 job.2
  startFit : start < R
  jobAt : log[i]?=some job
  current : I prior s
  stable : ∀(xs : List Piece) u v,I xs u → v.mem 63=frame →
    (∀j,128 ≤ j → j < frame ∨ frame+12 ≤ j → v.mem j=u.mem j) → I xs v
  read : ∀u,I prior u → layout frame logBase table start bank i log.length u →
    NativeErrataSubtreeRanks.Input R table start bank logBase i bs ids log job u
  subtype : let n:=width bs job.1
    let off:=offset bs job.1
    ∀u,I prior u → layout frame logBase table start bank i log.length u →
      u.mem 10=job.1.low → u.mem 11=job.1.count → u.mem 12=job.1.node →
      u.mem 8=bank+off → u.mem 9=n →
      wordsAt u.mem (bank+off) ((ids.drop off).take n) →
      ∃ (cost : ℕ) (v : NatState),cost ≤ subCost ∧ BEval R sub u cost v ∧ StateAfter frame I (prior++[.sub job.2]) u v
  pivotInput : ∀u,I (prior++[.sub job.2]) u → u.mem 63=frame →
    u.mem 3=table → u.mem 10=job.1.low → u.mem 11=job.1.count → u.mem 12=job.1.node →
    u.mem 42=start → u.mem 43=bank → 0 < job.1.count →
    NativeErrataPivotBucket.Input R table start bank bs ids job.1 job.2 u
  pivotType : ∀ (l r : WeightedGroups.Tree) (key : Item),job.2=.node l key r →
    ∀ (index : ℕ) (u : NatState),I (prior++[.sub job.2]) u → u.mem 63=frame → AtRank start bs job.1 index →
      bs[index]! = key → u.mem 41=index → u.mem 11=key.1 → u.mem 9=key.2 → u.mem 8=bank+mass (bs.take index) →
      wordsAt u.mem (bank+mass (bs.take index)) ((ids.drop (mass (bs.take index))).take key.2) →
      ∃ (cost : ℕ) (v : NatState),cost ≤ pivotCost ∧ BEval R pivot u cost v ∧
        StateAfter frame I (prior++handlesOf job) u v

def Spec : Prop :=
  (∀ (R frame table start bank logBase i : ℕ) (bs : List Item) (ids : List ℕ) (log : List Job)
    (job : Job) (sub pivot : Cmd) (subCost pivotCost : ℕ) (I : List Piece→NatState→Prop) (prior : List Piece)
    (s : NatState),Input R frame table start bank logBase i bs ids log job sub pivot subCost pivotCost I prior s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 41+subCost+pivotCost ∧
      BEval R (visit sub pivot) s cost d ∧ layout frame logBase table start bank (i+1) log.length d ∧
      I (prior++handlesOf job) d ∧ d.input=s.input ∧ d.output=s.output) ∧
  ∀sub pivot,sub.room → pivot.room → (visit sub pivot).room
end DynApproxIdx.Main.NativeErrataCatalogVisitRouting


