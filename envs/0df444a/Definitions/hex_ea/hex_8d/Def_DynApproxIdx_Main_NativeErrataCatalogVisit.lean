-- Prove2me | Definitions.hex_ea.hex_8d.Def_DynApproxIdx_Main_NativeErrataCatalogVisit
-- name    : DynApproxIdx_Main_NativeErrataCatalogVisit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:35:42.770732+00:00
-- url     : https://prove2.me/theorems/ea8dc533-ea03-5cf4-80fc-1afdff3112a0
-- title:
--   Visit one physical subtree and its optional singleton pivot
-- statement:
--   The program passes actual packed rank ranges to the two catalog consumers in abstract handle order and advances the physical job cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame
import Definitions.hex_2f.hex_bd.Def_DynApproxIdx_Main_NativeErrataSubtreeRanks
import Definitions.hex_03.hex_9d.Def_DynApproxIdx_Main_NativeErrataCatalogHandles

namespace DynApproxIdx.Main.NativeErrataCatalogVisit
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeErrataSubtreeRanks (offset width)
open NativeErrataRoutingBuild (Job)
open NativeErrataRoutingShape (AtRank Shape)
open WeightedGroups (Item mass)
open GroupRouting (Piece)
open NativeErrataCatalogHandles (handlesOf)

def cursorRegisters : List ℕ := [3,40,41,42,43,44]
def pivotRegisters : List ℕ := [3,10,11,12,42,43]
def saveCursor := NativeErrataCallFrame.save 0 cursorRegisters
def restoreCursor := NativeErrataCallFrame.restore 0 cursorRegisters
def savePivot := NativeErrataCallFrame.save 6 pivotRegisters
def restorePivot := NativeErrataCallFrame.restore 6 pivotRegisters

def pivotBranch (pivot : Cmd) :=
  Cmd.ifLt 0 (reg 11) (.seq NativeErrataPivotBucket.program pivot) .skip

def visit (sub pivot : Cmd) := Cmd.seq saveCursor (.seq NativeErrataSubtreeRanks.program
  (.seq savePivot (.seq sub (.seq restorePivot (.seq (pivotBranch pivot) (.seq restoreCursor (incr 41)))))))

def layout (frame logBase table start bank i total : ℕ) (s : NatState) : Prop :=
  s.mem 63=frame ∧ s.mem 3=table ∧ s.mem 40=logBase ∧ s.mem 41=i ∧
  s.mem 42=start ∧ s.mem 43=bank ∧ s.mem 44=total

def Held (frame : ℕ) (u v : NatState) : Prop := v.mem 63=frame ∧
  ∀ j,frame ≤ j → j < frame+12 → v.mem j=u.mem j

def StateAfter (frame : ℕ) (I : List Piece→NatState→Prop) (xs : List Piece) (u v : NatState) : Prop :=
  I xs v ∧ Held frame u v ∧ v.input=u.input ∧ v.output=u.output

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
    ∀u,I prior u → u.mem 63=frame → u.mem 8=bank+off → u.mem 9=n →
      wordsAt u.mem (bank+off) ((ids.drop off).take n) →
      ∃ (cost : ℕ) (v : NatState),cost ≤ subCost ∧ BEval R sub u cost v ∧ StateAfter frame I (prior++[.sub job.2]) u v
  pivotInput : ∀u,I (prior++[.sub job.2]) u → u.mem 63=frame →
    u.mem 3=table → u.mem 10=job.1.low → u.mem 11=job.1.count → u.mem 12=job.1.node →
    u.mem 42=start → u.mem 43=bank → 0 < job.1.count →
    NativeErrataPivotBucket.Input R table start bank bs ids job.1 job.2 u
  pivotType : ∀ (l r : WeightedGroups.Tree) (key : Item),job.2=.node l key r →
    ∀ (index : ℕ) (u : NatState),I (prior++[.sub job.2]) u → u.mem 63=frame → AtRank start bs job.1 index →
      bs[index]! = key → u.mem 11=key.1 → u.mem 9=key.2 → u.mem 8=bank+mass (bs.take index) →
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
end DynApproxIdx.Main.NativeErrataCatalogVisit


