-- Prove2me | Definitions.hex_3d.hex_72.Def_DynApproxIdx_Main_NativeSealParseEdit
-- name    : DynApproxIdx_Main_NativeSealParseEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:02:25.887607+00:00
-- url     : https://prove2.me/theorems/3d720c91-d22e-5eee-bf09-dbfae306926b
-- title:
--   Seal a native parse edit and enter exact fallback if its top has not contracted
-- statement:
--   The code measures the real terminal splice, synchronizes the public text count with directory row zero, and initializes the shared raw fallback frame precisely when the top has more than one live symbol.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_10.hex_f2.Def_DynApproxIdx_Main_NativePublishTerminalParse
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main.NativeSealParseEdit
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open FixedScaleController (header directory)
open NativeFallbackEditFrame (base)
open NativeRejectedHardQuery (flagCell)
open NativePublishTerminalParse (terminal codeOf)
open NativeNumericFormation (wordsAt)

def sourceCount := directory+1
def textCount := header+3
def lengthCommit := Cmd.store (.lit textCount) (.load (.lit sourceCount))
def modeSwitch := Cmd.ifLt 1 (reg 38) NativeEnterRejectedMode.program .skip
def program := Cmd.seq NativePublishTerminalParse.program (.seq lengthCommit modeSwitch)

structure Input (R start source U inv root n : ℕ) (before removed added after : List ℕ) (s : NatState) : Prop where
  parse : NativePublishTerminalParse.Input R start source before removed added after s
  original : s.mem directory=root ∧ s.mem sourceCount=n ∧ s.mem 48=inv ∧ s.mem (header+7)=U
  room : sourceCount<R ∧ n<R ∧ root<R
  scale : 256 ≤ U
  areas : NativeEnterRejectedMode.descriptor U+6 ≤ inv ∧ NativeEnterRejectedMode.scratch U inv+28 < R

def Spec : Prop :=
  (∀ (R start source U inv root n : ℕ) (before removed added after : List ℕ) (s : NatState),
    Input R start source U inv root n before removed added after s →
    ∃ (cost : ℕ) (d : NatState),cost≤31 ∧ BEval R program s cost d ∧
      d.mem textCount=n ∧ d.mem flagCell=(if 1 < after.length then 1 else 0) ∧
      (after.length ≤ 1 → d.mem terminal=codeOf after) ∧
      (1 < after.length → wordsAt d.mem base (NativeEnterRejectedMode.config U inv root)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → j∉([flagCell,terminal,textCount] : List ℕ) →
        (after.length ≤ 1 ∨ j<base ∨ base+8≤j) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeSealParseEdit


