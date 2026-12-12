-- Prove2me | Definitions.hex_5f.hex_6f.Def_DynApproxIdx_Main_NativeGoodEmptyPreparedEdit
-- name    : DynApproxIdx_Main_NativeGoodEmptyPreparedEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T08:19:18.412407+00:00
-- url     : https://prove2.me/theorems/5f6f630e-e609-5417-9e28-9d2bd766e69a
-- title:
--   Prepare the first insertion from the empty state
-- statement:
--   For the first insertion into an initialized empty fixed-scale text, first install the empty raw dictionary and then run the ordinary edit ingress and measured patch preparation. Under the machine room, address, edit-validity, and buffer-fit assumptions, this yields the actual prepared edit state and its bounded RAM execution.
-- source:
--   Dynamic Approximate Text Indexing, dynamic edit preparation and initialization.

import Definitions.hex_2a.hex_1e.Def_DynApproxIdx_Main_NativeGoodEmptyLiveSetup
import Definitions.hex_59.hex_44.Def_DynApproxIdx_Main_NativeGoodEditStartPreparedWithPointerInstall

namespace DynApproxIdx.Main.NativeGoodEmptyPreparedEdit
open RangeTree.RAM
open NativeGoodEmptyLiveSeed (seed)
open NativeGoodEmptyLiveSetup (Spec)
open NativeGoodEditStartPreparedWithPointerInstall
open NativeLetterIngress (Edit allocated duration)
open NativeStartEditDirectory (Prepared)
open NativeRawBaseReplacement (used)
open NativeRunRejectedEdit (spliceScale)
open NativeEnterRejectedMode (width middle descriptor)
open NativeRejectedHardQuery (flagCell)
open SignatureArena (Bin encode spliceWords)
open NativeRawBaseEditMeaning (replacement)
open FixedScaleController (header directory)

def program (U inv B top : ℕ) : Cmd :=
  Cmd.seq (NativeGoodEmptyLiveSetup.program U inv B top)
    (NativeGoodEditStartPreparedWithPointerInstall.program U inv)

/-- Seed the empty raw interface, then prepare the first insertion through the same good-mode
ingress and measured patch code used after later operations. -/
def Spec : Prop :=
  ∀ (R U inv B top i : ℕ) (s : NatState) (e : Edit),
    256 ≤ U → NativeEnterRejectedMode.descriptor U + 6 ≤ inv →
    NativeEnterRejectedMode.scratch U inv + 28 < R →
    160 < top → top < R → 3 ≤ B → B < R → 8 ≤ U → 2 < R → inv + 2 < R →
    s.mem directory = 0 → s.mem (header + 3) = 0 → s.mem (header + 7) = U →
    s.mem flagCell = 0 →
    (e.operation i).Valid [] → (e.radix B)^3 < R →
    top + allocated (none : OrderedNameTable.Table) e + used e +
      1100 * spliceScale 0 e.newLength ^ 2 ≤ width U →
    (∀ id < 1, top + allocated (none : OrderedNameTable.Table) e + used e +
      spliceWords (none : OrderedNameTable.Table) (replacement e id) i e.oldLength ≤ width U) →
    (NatState.put (seed U inv B top s) flagCell 1).mem 4 = e.tag →
    (NatState.put (seed U inv B top s) flagCell 1).mem 45 = i →
    e.rawInput ((seed U inv B top s).put flagCell 1) →
    ∃ (cost words : ℕ) (s₀ u d : NatState) (L' : List ParseSymbol),
      cost ≤ duration (none : OrderedNameTable.Table) (none : Option SignatureArena.Bin) e + 5 ∧
      words ≤ allocated (none : OrderedNameTable.Table) e ∧
      BEval R (program U inv B top) s (18 + cost) d ∧
      Prepared R B top (width U) (middle U) (middle U) (descriptor U) inv
        i (none : OrderedNameTable.Table) [] e [] s₀ u d words L'

end DynApproxIdx.Main.NativeGoodEmptyPreparedEdit


