-- Prove2me | Definitions.hex_a0.hex_15.Def_DynApproxIdx_Main_IndexedQueryData_PreparedTextIndex
-- name    : DynApproxIdx_Main_IndexedQueryData_PreparedTextIndex
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T23:53:14.013353+00:00
-- url     : https://prove2.me/theorems/a015fb9d-bfa5-5ecb-b302-9634027e87ef
-- title:
--   Text-side data for an indexed residual query: compression path, vocabulary, row index and window condition
-- statement:
--   A fixed-scale dynamic approximate text index answers a **residual** query — a query whose
--   pattern is longer than the error threshold, so that direct enumeration does not apply — by searching a
--   persistent, level-wise compressed representation of the text. This structure records exactly what the
--   text side has to provide for that search, once the pattern has been split and a level $v$ selected.
--
--   Concretely, for a text $T$, threshold $k$, pattern length $|P|$, a parse schedule $\mathit{ops}$
--   (a list of compression passes) and the resulting level function $TL$:
--
--   * $TL$ is the schedule applied to the letters of $T$: $TL_0 = T$ letter by letter, and each pass maps
--     level $j$ to level $j+1$;
--   * the schedule compresses the whole text to at most one symbol at the top level;
--   * a vocabulary covers every symbol that occurs in the parsed pattern;
--   * the row index is a sound measured sequence whose leaves are the parse runs of the text at level $v$;
--   * a width function records the spelled length of every symbol;
--   * and every **window** of $|P| - k$ consecutive letters compresses to at most one symbol.
--
--   The last condition is the one that makes the index fast: it is what lets an interval test decide, for
--   any interval of positions, whether it contains an approximate occurrence, in time depending only on
--   the pattern and the number of answers, not on the text length. It is also the condition that is *not*
--   automatic — a schedule that compresses the text as a whole need not compress its windows — so this
--   file states it as data of the certificate rather than deriving it.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Persistent text-side data of the indexed reporting step.

/-
The persistent data a residual (indexed) query needs from the text side of a fixed-scale
dynamic approximate text index.
-/
import Definitions.hex_35.hex_93.Def_DynApproxIdx_Main_FragmentCover
import Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression
import Definitions.hex_fc.hex_0c.Def_DynApproxIdx_Main_IndexedAnchorRows
import Definitions.hex_b7.hex_a3.Def_DynApproxIdx_Main_MeasuredSequence
import Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys
import Definitions.hex_5c.hex_95.Def_DynApproxIdx_Main_PatternSplitNodes
import Definitions.hex_13.hex_7f.Def_DynApproxIdx_Main_NamedFragmentLCE

namespace DynApproxIdx.Main.IndexedQueryData

open DynApproxIdx.Main IndexedFragmentKeys MeasuredSequence IndexedAnchorRows NamedFragmentLCE

/-- The text-side data an indexed residual query consumes once the pattern split has selected the
level `v`: the compression path of the text through the parse schedule `ops`, the vocabulary that
covers every symbol of the parsed pattern, a sound balanced row index whose leaves are the parse
runs at level `v`, the width of each symbol, and the window condition that a fragment of length
`|P| - k` compresses to a single symbol. -/
structure PreparedTextIndex (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (v : ℕ) (T : List ℕ) (TL : ℕ → List ParseSymbol)
    (names : List ParseSymbol) (tree : RowSeq) (widthOf : ParseSymbol → ℕ) : Prop where
  /-- The layer function is the schedule applied to the text. -/
  path : CompressionPath TL 0 ops
  /-- Level zero is the text, letter by letter. -/
  base : TL 0 = T.map ParseSymbol.letter
  /-- The schedule compresses the whole text to at most one symbol. -/
  finished : (TL ops.length).length ≤ 1
  /-- Every symbol of the parsed pattern occurs in the shared vocabulary. -/
  names_cover : ∀ s ∈ symbols (build (T.map ParseSymbol.letter) ops), s ∈ names
  /-- The row index is a sound measured sequence. -/
  tree_sound : Sound operations tree
  /-- Its leaves are the parse runs of the text at the selected level. -/
  tree_flatten : flatten tree =
    (parseRuns (topLayer (T.map ParseSymbol.letter) (ops.take v))).map packed
  /-- The width function is the spelled length. -/
  widths : ∀ x, widthOf x = x.spell.length
  /-- A window of `|P| - k` letters compresses to at most one symbol. -/
  windows : ∀ lo hi, lo ≤ hi → hi ≤ T.length →
    (topLayer (layerSlice (T.map ParseSymbol.letter) lo
      (min T.length (hi + (P.length - k)))) ops).length ≤ 1

end DynApproxIdx.Main.IndexedQueryData


