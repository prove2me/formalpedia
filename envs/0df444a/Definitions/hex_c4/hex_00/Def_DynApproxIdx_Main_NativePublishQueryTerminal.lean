-- Prove2me | Definitions.hex_c4.hex_00.Def_DynApproxIdx_Main_NativePublishQueryTerminal
-- name    : DynApproxIdx_Main_NativePublishQueryTerminal
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:14:20.850372+00:00
-- url     : https://prove2.me/theorems/c40069f8-79bb-5231-b46d-5218e93bf29c
-- title:
--   Publish the final query identifier from its actual top row
-- statement:
--   The word RAM publishes the empty or singleton terminal tag used by the physical query comparison.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ca.hex_5d.Def_DynApproxIdx_Main_NativeFinishParsedQuery

namespace DynApproxIdx.Main.NativePublishQueryTerminal
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativePublishTerminalParse (codeOf)

def cell (f : ℕ) := f+29
def target := reg 63+29
def readRoot := Cmd.set 50 (.load (reg 62))
def writeCode := Cmd.ifLt 0 (reg 50) (.store target (Expr.load (reg 50+1)+1)) (.store target 0)
def program := Cmd.seq readRoot writeCode

structure Input (R f row root : ℕ) (ids : List ℕ) (s : NatState) : Prop where
  range : 128 ≤ f ∧ f+30 < R ∧ 128 ≤ row ∧ row < R ∧ root < R
  fields : s.mem 63=f ∧ s.mem 62=row ∧ s.mem row=root
  terminal : ids.length ≤ 1 ∧ (root=0 ↔ ids=[]) ∧
    ∀id∈ids,128 ≤ root ∧ root+1 < R ∧ s.mem (root+1)=id ∧ id+1 < R

def Spec : Prop :=
  (∀ (R f row root : ℕ) (ids : List ℕ) (s : NatState),Input R f row root ids s →
    ∃ d,BEval R program s 3 d ∧ d.mem (cell f)=codeOf ids ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i≠50 → i≠cell f → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativePublishQueryTerminal


