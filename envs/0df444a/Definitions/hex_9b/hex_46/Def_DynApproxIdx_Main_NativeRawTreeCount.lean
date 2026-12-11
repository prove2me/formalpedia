-- Prove2me | Definitions.hex_9b.hex_46.Def_DynApproxIdx_Main_NativeRawTreeCount
-- name    : DynApproxIdx_Main_NativeRawTreeCount
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:12:03.530959+00:00
-- url     : https://prove2.me/theorems/9b467717-5d51-583a-9b01-5e15251f4642
-- title:
--   The leaf count of a sound raw base tree
-- statement:
--   If a sound raw base tree's entries spell a text over a vocabulary, its stored leaf count equals the text length.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6b.hex_15.Def_DynApproxIdx_Main_NativeRawBaseEditMeaning

namespace DynApproxIdx.Main.NativeRawTreeCount
open SignatureArena OrderedNameTable MeasuredSequence
open NativeLetterIngress (entries)
open NumericParsePass (spells)

/-- A sound raw base tree whose entries spell a text over a vocabulary stores the text length
as its leaf count. -/
def Spec : Prop :=
  ∀ (x : Table) (L : List ParseSymbol) (T : List ℕ),
    Sound orderOps x → spells L ((entries (x.map encode)).map Prod.snd) (T.map ParseSymbol.letter) →
    optCount x=T.length
end DynApproxIdx.Main.NativeRawTreeCount


