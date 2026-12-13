-- Prove2me | Definitions.hex_44.hex_16.Def_DynApproxIdx_Main_NativeParseCanonicalSnapshotsEmptyImage
-- name    : DynApproxIdx_Main_NativeParseCanonicalSnapshotsEmptyImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T14:28:06.097707+00:00
-- url     : https://prove2.me/theorems/44167f7d-a558-5187-ae02-a7042775a68d
-- title:
--   The empty parse image has a canonical empty snapshot invariant
-- statement:
--   Any parse image whose tables are all empty can be represented with canonical empty-vocabulary decoders and namers, and satisfies the per-level modeled snapshot invariant with the empty shared vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_3a.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterEmptyMapChange
import Definitions.hex_ac.hex_58.Def_DynApproxIdx_Main_NativeParseLevelCanonicalVocabularySnapshots

namespace DynApproxIdx.Main.NativeParseCanonicalSnapshotsEmptyImage
open NativeParseLevelsNoLetterEmptyMapChange NativeParseLevelCanonicalVocabularySnapshots
open NativeParseLevelsNoLetter NativeFaithfulExtend
open NativeNumericFormation FixedScaleController

/-- An empty persistent parse hierarchy can be equipped with the canonical empty vocabulary
snapshot at every level. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H top U : ℕ) (rows : ℕ → FixedScaleController.PassRow)
    (dones : NativeNumericFormation.Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (s : RangeTree.RAM.NatState),
    ImageWithNoLetter ops arenas D H top U rows (fun _ => none) dones decs names s →
    ImageWithNoLetter ops arenas D H top U rows (fun _ => none) dones
      (fun _ => vocDec []) (fun _ => vocName []) s ∧
    NativeParseLevelCanonicalVocabularySnapshots.Holds H (fun _ => none)
      (fun _ => []) (fun _ => vocDec []) (fun _ => vocName []) []

end DynApproxIdx.Main.NativeParseCanonicalSnapshotsEmptyImage


