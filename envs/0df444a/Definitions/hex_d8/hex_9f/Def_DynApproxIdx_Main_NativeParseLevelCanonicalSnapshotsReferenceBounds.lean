-- Prove2me | Definitions.hex_d8.hex_9f.Def_DynApproxIdx_Main_NativeParseLevelCanonicalSnapshotsReferenceBounds
-- name    : DynApproxIdx_Main_NativeParseLevelCanonicalSnapshotsReferenceBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T14:22:14.265323+00:00
-- url     : https://prove2.me/theorems/d89fbbc3-8022-5459-9509-59d564bff9c4
-- title:
--   Canonical parse vocabulary snapshots imply global reference bounds
-- statement:
--   If each parse level has a modeled canonical vocabulary snapshot that prefixes the current shared vocabulary, then every identifier in every parse table indexes the current shared vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_ac.hex_58.Def_DynApproxIdx_Main_NativeParseLevelCanonicalVocabularySnapshots
import Definitions.hex_e3.hex_55.Def_DynApproxIdx_Main_NativeParseLevelsReferenceBounds

namespace DynApproxIdx.Main.NativeParseLevelCanonicalSnapshotsReferenceBounds
open NativeParseLevelCanonicalVocabularySnapshots NativeParseLevelsReferenceBounds
open NumericParsePass OrderedNameTable

/-- Canonical vocabulary snapshots imply that every parse-level identifier is in range of the
current shared vocabulary. -/
def Spec : Prop :=
  ∀ (H : ℕ) (xs : ℕ → Table) (snapshots : ℕ → List ParseSymbol)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (global : List ParseSymbol),
    NativeParseLevelCanonicalVocabularySnapshots.Holds H xs snapshots decs names global →
    NativeParseLevelsReferenceBounds.Holds H xs global

end DynApproxIdx.Main.NativeParseLevelCanonicalSnapshotsReferenceBounds


