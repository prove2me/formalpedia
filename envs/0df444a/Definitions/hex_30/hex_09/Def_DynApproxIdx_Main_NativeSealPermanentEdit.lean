-- Prove2me | Definitions.hex_30.hex_09.Def_DynApproxIdx_Main_NativeSealPermanentEdit
-- name    : DynApproxIdx_Main_NativeSealPermanentEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:04:01.620376+00:00
-- url     : https://prove2.me/theorems/30096a5e-9237-50ac-8936-064233a9ef1b
-- title:
--   Seal a permanent edit using its actual inverse plane
-- statement:
--   The native code recomputes the inverse-plane address from the stable controller header after the parse loop, then publishes the terminal parse and raw text count and enters fallback exactly on rejection.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_48.hex_84.Def_DynApproxIdx_Main_NativePermanentEditLayout
import Definitions.hex_3d.hex_72.Def_DynApproxIdx_Main_NativeSealParseEdit

namespace DynApproxIdx.Main.NativeSealPermanentEdit
open RangeTree.RAM
open FixedScaleController (header)
open NativePermanentEditLayout (inverse)
open NativeFallbackEditFrame (base)
open NativeRejectedHardQuery (flagCell)
open NativeSealParseEdit (textCount)
open NativePublishTerminalParse (terminal codeOf)
open NativeNumericFormation (wordsAt)

def restoreInverse := Cmd.set 48 ((104+2*Expr.load (.lit (header+5)))*Expr.load (.lit (header+7)))
def program := Cmd.seq restoreInverse NativeSealParseEdit.program

def Spec : Prop :=
  (∀ (R start source U H root n : ℕ) (before removed added after : List ℕ) (s : NatState),
    256 ≤ U → inverse U H < R → s.mem (header+5)=H → s.mem (header+7)=U →
    NativeSealParseEdit.Input R start source U (inverse U H) root n before removed added after (s.put 48 (inverse U H)) →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 32 ∧ BEval R program s cost d ∧
      d.mem textCount=n ∧ d.mem flagCell=(if 1 < after.length then 1 else 0) ∧
      (after.length ≤ 1 → d.mem terminal=codeOf after) ∧
      (1 < after.length → wordsAt d.mem base (NativeEnterRejectedMode.config U (inverse U H) root)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → j∉([flagCell,terminal,textCount] : List ℕ) →
        (after.length ≤ 1 ∨ j < base ∨ base+8 ≤ j) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeSealPermanentEdit


