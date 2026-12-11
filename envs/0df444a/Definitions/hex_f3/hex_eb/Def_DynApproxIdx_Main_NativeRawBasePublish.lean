-- Prove2me | Definitions.hex_f3.hex_eb.Def_DynApproxIdx_Main_NativeRawBasePublish
-- name    : DynApproxIdx_Main_NativeRawBasePublish
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:51:52.807762+00:00
-- url     : https://prove2.me/theorems/f3ebbb82-b66c-5583-8d0a-e4390c594c6d
-- title:
--   Publish the real raw base root and text size
-- statement:
--   The RAM reads the new root population, including the empty-root case, and updates the physical raw base, source cursor and current text length.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_45.hex_8d.Def_DynApproxIdx_Main_NativeRawBaseReplacement
import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout

namespace DynApproxIdx.Main.NativeRawBasePublish
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open SignatureArena (cell)
open FixedScaleController (header directory)

def measure := Cmd.ifLt 0 (reg 54) (.set 5 (cell 54 12)) (.set 5 0)
def publish := cmds [.store (.lit (header+8)) (reg 6),.store (.lit directory) (reg 54),.store (.lit (header+3)) (reg 5)]
def program := Cmd.seq measure publish
def changed : List ℕ := [header+8,directory,header+3]

structure Input (R top root n : ℕ) (s : NatState) : Prop where
  limits : directory<R ∧ top<R ∧ root<R ∧ n<R
  layout : s.mem 6=top ∧ s.mem 54=root
  count : (root=0 ∧ n=0) ∨ (128 ≤ root ∧ s.mem (root+12)=n)

def Spec : Prop :=
  (∀ (R top root n : ℕ) (s : NatState),Input R top root n s →
    ∃ d,BEval R program s 5 d ∧ d.mem (header+8)=top ∧ d.mem directory=root ∧ d.mem (header+3)=n ∧
      d.input=s.input ∧ d.output=s.output ∧ (∀j,j≠5 → j∉changed → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeRawBasePublish


