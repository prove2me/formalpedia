-- Prove2me | Definitions.hex_59.hex_44.Def_DynApproxIdx_Main_NativeGoodEditStartPreparedWithPointerInstall
-- name    : DynApproxIdx_Main_NativeGoodEditStartPreparedWithPointerInstall
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T02:05:37.466557+00:00
-- url     : https://prove2.me/theorems/59441e25-285a-59f3-9e6e-80d2958024ec
-- title:
--   Compose pointer installation with measured good edit preparation
-- statement:
--   The constructor installs both middle-window pointers in the live state, runs the accepted good-edit ingress and measured letter preparation, and returns the precise prepared edit-directory state with the combined operation cost.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d1.hex_92.Def_DynApproxIdx_Main_NativeGoodEditPointerInstall
import Definitions.hex_aa.hex_60.Def_DynApproxIdx_Main_NativeGoodEditStartPrepared

namespace DynApproxIdx.Main.NativeGoodEditStartPreparedWithPointerInstall
open RangeTree.RAM NativeGoodEditPointerInstall NativeGoodEditStartPrepared
open NativeGoodEditIngressProgram NativeStartEditDirectory

/-- Install the shared middle pointers, then run the good-live ingress and measured preparation. -/
def program (U inv : ℕ) : Cmd :=
  Cmd.seq (NativeGoodEditPointerInstall.program U)
    (Cmd.seq (NativeGoodEditIngressProgram.program U inv) NativeStartEditDirectory.program)

def Spec : Prop :=
  ∀ (R U inv B top i : ℕ) (t : OrderedNameTable.Table) (L : List ParseSymbol)
    (old : OrderedNameTable.Table) (T : List ℕ) (e : NativeLetterIngress.Edit) (s : NatState),
    NativeGoodEditIngress.GoodLive R U inv B top t L old T s →
    (e.operation i).Valid T → (e.radix B)^3 < R →
    top + NativeLetterIngress.allocated t e + NativeRawBaseReplacement.used e +
      1100 * NativeRunRejectedEdit.spliceScale T.length e.newLength ^ 2 ≤ NativeEnterRejectedMode.width U →
    (∀ id < L.length + 1, top + NativeLetterIngress.allocated t e +
      NativeRawBaseReplacement.used e +
      SignatureArena.spliceWords old (NativeRawBaseEditMeaning.replacement e id) i e.oldLength ≤
      NativeEnterRejectedMode.width U) →
    (s.put NativeRejectedHardQuery.flagCell 1).mem 4 = e.tag →
    (s.put NativeRejectedHardQuery.flagCell 1).mem 45 = i →
    e.rawInput (s.put NativeRejectedHardQuery.flagCell 1) →
    ∃ (cost words : ℕ) (s₀ u d : NatState) (L' : List ParseSymbol),
      cost ≤ NativeLetterIngress.duration t (old.map SignatureArena.encode) e + 5 ∧
      words ≤ NativeLetterIngress.allocated t e ∧
      BEval R (program U inv) s (7+cost) d ∧
      NativeStartEditDirectory.Prepared R B top (NativeEnterRejectedMode.width U)
        (NativeEnterRejectedMode.middle U) (NativeEnterRejectedMode.middle U)
        (NativeEnterRejectedMode.descriptor U) inv i t L e T s₀ u d words L'

end DynApproxIdx.Main.NativeGoodEditStartPreparedWithPointerInstall


