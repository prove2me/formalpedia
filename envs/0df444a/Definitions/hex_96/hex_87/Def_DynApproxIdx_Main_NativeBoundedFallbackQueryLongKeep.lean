-- Prove2me | Definitions.hex_96.hex_87.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryLongKeep
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryLongKeep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T17:55:06.008055+00:00
-- url     : https://prove2.me/theorems/968785be-7e10-5a7a-ad35-9d3f632f60f2
-- title:
--   Oversized fallback queries preserve the live heap while returning no matches
-- statement:
--   If a query pattern is longer than the Hamming or edit-distance occurrence cutoff, the bounded fallback query program drains the pattern, returns the empty answer, and preserves all high heap cells.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_5a.hex_9f.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAM

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryLongKeep
open NativeBoundedFallbackQueryRAM (Input)
open NativeBoundedFallbackQueryInput (cutoff)

/-- On the oversized-pattern branch, the fallback consumes the query and returns no answers
without changing any heap cell. This is the branch needed to preserve the live raw-text image. -/
def Spec : Prop :=
  ∀ (R frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s : RangeTree.RAM.NatState),
    Input R frame B top root inv a b tmp k x names P T tail κ s →
    cutoff κ T.length k<P.length →
    ∃ (t : ℕ) (d : RangeTree.RAM.NatState),
      t≤4*P.length+18+NativeBoundedFallbackQueryRAM.fallbackTime x P.length T.length k κ ∧
      RangeTree.RAM.BEval R (NativeBoundedFallbackQueryRAM.program frame) s t d ∧
      AnswerOK k P T [] κ ∧ d.input=tail ∧ d.output=s.output ∧
      ∀j,128≤j → d.mem j=s.mem j
end DynApproxIdx.Main.NativeBoundedFallbackQueryLongKeep


