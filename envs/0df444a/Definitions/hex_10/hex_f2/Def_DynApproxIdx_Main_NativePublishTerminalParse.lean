-- Prove2me | Definitions.hex_10.hex_f2.Def_DynApproxIdx_Main_NativePublishTerminalParse
-- name    : DynApproxIdx_Main_NativePublishTerminalParse
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:57:17.648717+00:00
-- url     : https://prove2.me/theorems/10f2adf6-4b2e-5b98-acb4-02ced16b4dcd
-- title:
--   Measure and publish the top parse after the final native patch
-- statement:
--   The native terminal code reads the actual delete and replacement sizes, measures the resulting population, and sets the sticky flag when there is more than one live top symbol. Empty and singleton terminal states are encoded exactly.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_71.hex_49.Def_DynApproxIdx_Main_NativeStickyRejection
import Definitions.hex_dd.hex_f0.Def_DynApproxIdx_Main_DirectoryParseRepair

namespace DynApproxIdx.Main.NativePublishTerminalParse
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open FixedScaleController (header setAll)
open DirectoryParseRepair (removeCell lengthCell arrayCell loadWord)
open NativeRejectedHardQuery (flagCell)
open NativeNumericFormation (wordsAt)

def terminal := header+6
def codeOf (x : List ℕ) := (x.head?.map (·+1)).getD 0
def oldLength := Cmd.seq (.set 38 0) (.ifLt 0 (loadWord terminal) (.set 38 1) .skip)
def measure := Cmd.seq oldLength (setAll [(39,loadWord removeCell),(40,loadWord lengthCell),(38,reg 38-reg 39+reg 40)])
def writeEmpty := Cmd.store (.lit terminal) 0
def writeSingleton := Cmd.store (.lit terminal) (.load (loadWord arrayCell)+1)
def singleton := Cmd.ifLt 0 (reg 40) writeSingleton .skip
def publish := Cmd.ifLt (reg 38) 2 (.ifLt (reg 38) 1 writeEmpty singleton) .skip
def program := Cmd.seq measure (.seq (NativeStickyRejection.program 38) publish)

structure Input (R start source : ℕ) (before removed added after : List ℕ) (s : NatState) : Prop where
  size : before.length ≤ 1
  splice : ∃left right : List ℕ, left.length=start ∧ before=left++removed++right ∧ after=left++added++right
  oldCode : s.mem terminal=codeOf before
  cuts : s.mem removeCell=removed.length ∧ s.mem lengthCell=added.length
  payload : s.mem arrayCell=source ∧ ∀v,added.head?=some v → s.mem source=v
  fresh : s.mem flagCell=0
  fits : 160 < R ∧ 160 < source ∧ source < R ∧ codeOf before < R ∧ added.length+1 < R ∧
    ∀v∈added,v+1 < R

def Spec : Prop :=
  (∀ (R start source : ℕ) (before removed added after : List ℕ) (s : NatState),
    Input R start source before removed added after s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 12 ∧ BEval R program s cost d ∧ d.mem 38=after.length ∧
      d.mem flagCell=(if 1 < after.length then 1 else 0) ∧
      (after.length ≤ 1 → d.mem terminal=codeOf after) ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,j∉([38,39,40,flagCell,terminal] : List ℕ) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativePublishTerminalParse


