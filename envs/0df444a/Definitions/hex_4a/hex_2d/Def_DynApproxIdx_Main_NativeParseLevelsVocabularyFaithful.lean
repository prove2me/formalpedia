-- Prove2me | Definitions.hex_4a.hex_2d.Def_DynApproxIdx_Main_NativeParseLevelsVocabularyFaithful
-- name    : DynApproxIdx_Main_NativeParseLevelsVocabularyFaithful
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T15:15:04.29783+00:00
-- url     : https://prove2.me/theorems/4a2d39cf-865f-52d6-916d-42fcb74958b2
-- title:
--   Entry faithfulness from a persistent parse image
-- statement:
--   At any stored parse level, if the level's decoder and namer are the canonical index and first-occurrence maps of a duplicate-free vocabulary that models its table, then the persistent image's faithful-context invariant implies every table entry is faithful and every referenced ID is in range.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithfulness of persistent parse-level dictionaries.

import Definitions.hex_f0.hex_2d.Def_DynApproxIdx_Main_NativeParseLevels
import Definitions.hex_0b.hex_0f.Def_DynApproxIdx_Main_NativeFaithfulEntries
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeParseLevelsVocabularyFaithful
open FixedScaleController NativeMeasuredSplice SignatureArena OrderedNameTable RangeTree.RAM NativeNumericFormation NativeParseLevels NativeFaithfulEntries NativeFaithfulExtend
open MeasuredSequence NumericParsePass

/-- The persistent image supplies entry faithfulness and vocabulary-index bounds for a level when
its decoder and namer are the canonical maps of that vocabulary. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState)
    (j : ℕ) (L : List ParseSymbol),
    Image ops arenas D H top U rows xs dones decs names s → j < H →
    models (xs j) L → decs j = vocDec L → names j = vocName L →
    (∀ e ∈ flatten (xs j), e.2 < L.length) ∧
    (∀ e ∈ flatten (xs j), leafOK (ops j) (vocDec L) (vocName L) e)
end DynApproxIdx.Main.NativeParseLevelsVocabularyFaithful


