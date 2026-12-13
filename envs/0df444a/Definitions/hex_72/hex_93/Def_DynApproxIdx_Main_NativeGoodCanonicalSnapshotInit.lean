-- Prove2me | Definitions.hex_72.hex_93.Def_DynApproxIdx_Main_NativeGoodCanonicalSnapshotInit
-- name    : DynApproxIdx_Main_NativeGoodCanonicalSnapshotInit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T14:34:27.891229+00:00
-- url     : https://prove2.me/theorems/72937955-ca25-536e-aa6a-8f1a6acee0d3
-- title:
--   The empty good-mode initialization seeds canonical parse snapshots
-- statement:
--   The initialized empty-text parse hierarchy can choose canonical empty-vocabulary decoding and naming at every level, while retaining the concrete paired image and establishing the modeled snapshot invariant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_7f.hex_13.Def_DynApproxIdx_Main_NativeGoodPairedTextImageInit
import Definitions.hex_44.hex_16.Def_DynApproxIdx_Main_NativeParseCanonicalSnapshotsEmptyImage
import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage

namespace DynApproxIdx.Main.NativeGoodCanonicalSnapshotInit
open NativeGoodPairedTextImageInit NativeGoodPairedImage NativeParseLevelsNoLetter
open NativeParseLevelCanonicalVocabularySnapshots NativeGoodTextImage NativeParseLevelsInit
open FixedScaleController DirectoryParseRepair NativeNumericFormation NativeFaithfulExtend
open NativeEditFringes DualPatchFringes OrderedNameTable

/-- The good-mode empty-text initialization can choose canonical empty-vocabulary maps and seed
the modeled snapshot invariant at every parse level. -/
def Spec : Prop :=
  ∀ (w sc M X E N C b power k scale R B jobs : ℕ)
    (ops : ℕ → FragmentPass) (z : DynBrooks.Config w),
    let U := FixedScaleController.arenaSize b power scale
    let H := FixedScaleController.levels b scale
    FixedScaleController.Initialized b power k scale
      (FixedScaleController.observe (DynApproxIdx.Main.initConfig w [k, scale]))
      (FixedScaleController.observe z) →
    (∀ i, (FixedScaleController.observe (DynApproxIdx.Main.initConfig w [k, scale])).mem i = 0) →
    (∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) →
    B < R → 128 ≤ U → 66 * U + 32 ≤ jobs → jobs + U + 1 < R → H + 1 < R →
    FixedScaleController.firstSource b scale ≤ U → (71 + H) * U < R → z.coinPos = 0 →
    ∃ (paired : NativeGoodPairedImage.Image w sc M X E N C FixedScaleController.directory H U
        ops (NativeParseLevelsInit.arenas R B jobs U H) [] [] 0 z.mem)
      (rows : ℕ → FixedScaleController.PassRow) (dones : NativeNumericFormation.Pass → Finset ℕ)
      (decs : ℕ → ℕ → ParseSymbol) (names : ParseSymbol → ℕ),
      NativeParseLevelsNoLetter.ImageWithNoLetter ops (NativeParseLevelsInit.arenas R B jobs U H)
        FixedScaleController.directory H (FixedScaleController.firstSource b scale) U rows
        (fun _ => none) dones decs (fun _ => names) (NativeGoodPairedImage.state z.mem) ∧
      (∀ mo, DirectoryParseRepair.highReady
        (DirectoryParseRepair.minSource FixedScaleController.directory H) (dones mo)) ∧
      (∀ j, j < H → NativeEditFringes.sequence (decs j)
        (DualPatchFringes.form none) = NativeGoodTextImage.levelText ops [] j) ∧
      NativeParseLevelCanonicalVocabularySnapshots.Holds H (fun _ => none) (fun _ => [])
        decs (fun _ => names) []

end DynApproxIdx.Main.NativeGoodCanonicalSnapshotInit


