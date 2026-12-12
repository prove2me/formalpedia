-- Prove2me | Definitions.hex_b7.hex_a1.Def_DynApproxIdx_Main_NativeGoodEditIngressProgram
-- name    : DynApproxIdx_Main_NativeGoodEditIngressProgram
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T23:40:58.594597+00:00
-- url     : https://prove2.me/theorems/b7a19d20-ffd8-5c58-bca5-8c51f980a901
-- title:
--   Execute the good-mode edit ingress setup
-- statement:
--   For the live text image and a fitting valid edit, a constant length RAM prefix raises the temporary edit flag and installs the dictionary width and buffer pointers needed by the raw edit routine. It preserves the corresponding live image data and places the machine in the required edit setup.
-- source:
--   Supporting construction for the fixed-scale dynamic text index edit handler.

import Definitions.hex_d9.hex_cb.Def_DynApproxIdx_Main_NativeGoodEditIngress

namespace DynApproxIdx.Main.NativeGoodEditIngressProgram
open RangeTree.RAM
open NativeGoodEditIngress
open NativeRejectedHardQuery (flagCell)
open NativeEnterRejectedMode (width middle descriptor)
open NativeRawBaseEdit (Setup)

/-- Runtime prefix that raises the temporary edit-mode flag and installs the four
registers required by the raw edit ingress. -/
def program (U inv : ℕ) : Cmd :=
  Cmd.seq (.store (.lit flagCell) 1)
    (Cmd.seq (.set 48 (.lit inv))
      (Cmd.seq (.set 47 (.lit (width U)))
        (Cmd.seq (.set 58 (.lit (middle U))) (.set 59 (.lit (descriptor U))))))

def Spec : Prop :=
  ∀ (R U inv B top i : ℕ) (t : OrderedNameTable.Table) (L : List ParseSymbol)
    (old : OrderedNameTable.Table) (T : List ℕ) (e : NativeLetterIngress.Edit)
    (s : NatState),
    GoodLive R U inv B top t L old T s →
    (e.operation i).Valid T → (e.radix B)^3 < R →
    top + NativeLetterIngress.allocated t e + NativeRawBaseReplacement.used e +
      1100 * NativeRunRejectedEdit.spliceScale T.length e.newLength ^ 2 ≤ width U →
    (∀ id < L.length + 1, top + NativeLetterIngress.allocated t e +
      NativeRawBaseReplacement.used e +
      SignatureArena.spliceWords old (NativeRawBaseEditMeaning.replacement e id) i e.oldLength ≤ width U) →
    let s' := s.put flagCell 1
    s'.mem 4 = e.tag → s'.mem 45 = i → e.rawInput s' →
    ∃ d, BEval R (program U inv) s 5 d ∧
      Setup R B top (width U) (middle U) (descriptor U) inv
        (s'.mem FixedScaleController.directory) i t L e old T d

end DynApproxIdx.Main.NativeGoodEditIngressProgram


