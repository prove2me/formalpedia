-- Prove2me | Definitions.hex_ac.hex_58.Def_DynApproxIdx_Main_NativeParseLevelCanonicalVocabularySnapshots
-- name    : DynApproxIdx_Main_NativeParseLevelCanonicalVocabularySnapshots
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T12:58:28.751724+00:00
-- url     : https://prove2.me/theorems/ac58e556-629a-541c-bd5c-fde86da5743b
-- title:
--   Canonical per-level vocabulary snapshots survive global dictionary growth
-- statement:
--   Each stored parse table has a model vocabulary snapshot, with decoder and namer equal to the canonical maps for that snapshot. When one level is replaced by a newly modeled parse table and the shared vocabulary grows by prefix extension, the updated family retains these properties.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal invariant for the fixed-scale dynamic parse hierarchy and its append-only global vocabulary.

import Definitions.hex_62.hex_3f.Def_DynApproxIdx_Main_NativeParseLevelVocabularySnapshots
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeParseLevelCanonicalVocabularySnapshots
open NativeParseLevelVocabularySnapshots NativeFaithfulExtend
open NumericParsePass OrderedNameTable

/-- Each level retains a model vocabulary snapshot, canonical decoding and naming for that
snapshot, and a prefix relation to the current shared vocabulary. -/
def Holds (H : ℕ) (xs : ℕ → Table) (snapshots : ℕ → List ParseSymbol)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (global : List ParseSymbol) : Prop :=
  ∀ j, j < H → models (xs j) (snapshots j) ∧ snapshots j <+: global ∧
    decs j = vocDec (snapshots j) ∧ names j = vocName (snapshots j)

/-- After one parse level is replaced, its new model and canonical maps become that level's
snapshot; other levels keep their old snapshots and remain prefixes of the extended vocabulary. -/
def AdvanceSpec : Prop :=
  ∀ (H : ℕ) (xs : ℕ → Table) (snapshots : ℕ → List ParseSymbol)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (global global' : List ParseSymbol) (j : ℕ) (x' : Table) (snapshot' : List ParseSymbol)
    (dec' : ℕ → ParseSymbol) (name' : ParseSymbol → ℕ),
    Holds H xs snapshots decs names global → j < H → global <+: global' →
    models x' snapshot' → snapshot' <+: global' →
    dec' = vocDec snapshot' → name' = vocName snapshot' →
    Holds H (Function.update xs j x') (Function.update snapshots j snapshot')
      (Function.update decs j dec') (Function.update names j name') global'

end DynApproxIdx.Main.NativeParseLevelCanonicalVocabularySnapshots


