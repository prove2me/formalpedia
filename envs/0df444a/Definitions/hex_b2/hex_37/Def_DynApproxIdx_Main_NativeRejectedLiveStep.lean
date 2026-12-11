-- Prove2me | Definitions.hex_b2.hex_37.Def_DynApproxIdx_Main_NativeRejectedLiveStep
-- name    : DynApproxIdx_Main_NativeRejectedLiveStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:14:06.766183+00:00
-- url     : https://prove2.me/theorems/b2375159-57ab-5ad3-aaff-d319609a0866
-- title:
--   The live raw text after a fallback edit
-- statement:
--   After a fallback edit whose result image, configuration, flag and arena word are in place, the memory again holds the live raw text of the edited text with the extended vocabulary, and the vocabulary stays nonempty.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive
import Definitions.hex_9b.hex_46.Def_DynApproxIdx_Main_NativeRawTreeCount

namespace DynApproxIdx.Main.NativeRejectedLiveStep
open RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence
open NativeLetterIngress (Edit)
open NativeRawBaseEditMeaning (edited)
open FixedScaleController (header directory)
open NativeFallbackEditFrame (base)
open NativeRejectedHardQuery (flagCell)
open NativeNumericFormation (wordsAt)
open NativeEnterRejectedMode (width config)
open NativeRejectedLive (Live)

/-- A completed fallback edit leaves the live raw text of the edited text, with the radix,
dictionary, vocabulary and tree of the edit's result, provided the configuration, the flag and
the arena word survive and the new text and vocabulary still fit. -/
def Spec : Prop :=
  ∀ (R U inv B top endAt i id : ℕ) (t : Table) (L L' : List ParseSymbol) (old : Table) (T : List ℕ) (e : Edit)
    (s d : NatState),
    Live R U inv B top t L old T s → 0 < L.length → L <+: L' →
    NativeRawBaseEdit.ResultImage R B endAt (width U) inv i id t L' e old T d →
    wordsAt d.mem base (config U inv (d.mem directory)) → d.mem flagCell=1 → d.mem (header+7)=U →
    let T':=(e.operation i).apply T
    (∀a∈T',a<R) → T'.length+1 < R → L'.length+8 ≤ U → inv+L'.length+2 < R →
    Live R U inv (e.radix B) endAt (e.dictionary t) L' (edited e old i id) T' d ∧ 0 < L'.length
end DynApproxIdx.Main.NativeRejectedLiveStep


