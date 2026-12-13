-- Prove2me | Definitions.hex_62.hex_3f.Def_DynApproxIdx_Main_NativeParseLevelVocabularySnapshots
-- name    : DynApproxIdx_Main_NativeParseLevelVocabularySnapshots
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T12:43:25.980504+00:00
-- url     : https://prove2.me/theorems/623f8faa-6077-50ee-b3b7-2bfc598b3221
-- title:
--   Per-level parse vocabularies persist as prefixes of the growing global vocabulary
-- statement:
--   Each stored parse table keeps the vocabulary that modeled it when built. Replacing one level with a newly modeled parse table updates only that level snapshot. All untouched snapshots remain models of their tables and remain prefixes of the append-only global vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal bookkeeping lemma for the per-level parse vocabulary invariant used in the fixed-scale dynamic parse hierarchy.

import Definitions.hex_4c.hex_d8.Def_DynApproxIdx_Main_NumericParsePass

namespace DynApproxIdx.Main.NativeParseLevelVocabularySnapshots
open NumericParsePass OrderedNameTable

/-- Each stored parse table keeps the vocabulary that modeled it when that level was built.
That snapshot can be shorter than the current shared vocabulary, but it remains its prefix. -/
def Holds (H : ℕ) (xs : ℕ → Table) (snapshots : ℕ → List ParseSymbol)
    (global : List ParseSymbol) : Prop :=
  ∀ j, j < H → models (xs j) (snapshots j) ∧ snapshots j <+: global

/-- Replacing one parse level installs the vocabulary returned by that level's parse, while
older levels keep their own model snapshots and remain prefixes of the growing global list. -/
def AdvanceSpec : Prop :=
  ∀ (H : ℕ) (xs : ℕ → Table) (snapshots : ℕ → List ParseSymbol)
    (global global' : List ParseSymbol) (j : ℕ) (x' : Table) (snapshot' : List ParseSymbol),
    Holds H xs snapshots global → j < H → global <+: global' →
    models x' snapshot' → snapshot' <+: global' →
    Holds H (Function.update xs j x') (Function.update snapshots j snapshot') global'

end DynApproxIdx.Main.NativeParseLevelVocabularySnapshots


