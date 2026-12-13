-- Prove2me | Definitions.hex_45.hex_0e.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryLongKeepBare
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryLongKeepBare
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T18:06:25.243633+00:00
-- url     : https://prove2.me/theorems/450eb432-5b89-587a-bce2-dba4783c01b0
-- title:
--   Oversized fallback queries need no snapshot state and preserve the live heap
-- statement:
--   Given only the bounded query reader's input and an oversized pattern, the fallback RAM program consumes the input, returns the empty answer, and preserves every heap cell at index at least 128. No snapshot representation for the oversized pattern is needed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_5a.hex_9f.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAM

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryLongKeepBare
open NativeBoundedFallbackQueryInput (Input cutoff)

/-- The oversized branch alone needs no snapshot premise: it drains the pattern and preserves
the live heap while returning the empty answer. -/
def Spec : Prop :=
  ∀ (R frame a b tmp root inv k n : ℕ) (P T tail : List ℕ) (κ : QKind)
    (s : RangeTree.RAM.NatState),
    Input R frame a b tmp root inv k n κ P tail s →
    n=T.length →
    cutoff κ n k<P.length →
    ∃ (t : ℕ) (d : RangeTree.RAM.NatState),
      t≤4*P.length+18+NativeBoundedFallbackQueryRAM.fallbackTime none P.length T.length k κ ∧
      RangeTree.RAM.BEval R (NativeBoundedFallbackQueryRAM.program frame) s t d ∧
      AnswerOK k P T [] κ ∧ d.input=tail ∧ d.output=s.output ∧
      ∀j,128≤j → d.mem j=s.mem j
end DynApproxIdx.Main.NativeBoundedFallbackQueryLongKeepBare


