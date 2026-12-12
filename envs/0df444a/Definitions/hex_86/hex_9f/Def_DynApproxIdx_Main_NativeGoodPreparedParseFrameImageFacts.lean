-- Prove2me | Definitions.hex_86.hex_9f.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameImageFacts
-- name    : DynApproxIdx_Main_NativeGoodPreparedParseFrameImageFacts
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T13:38:10.201285+00:00
-- url     : https://prove2.me/theorems/869f0dee-53fa-5f69-a153-dc5bdd7f193f
-- title:
--   A nonempty parse image bounds its cursor and arena capacities
-- statement:
--   If a persistent parse image has at least one level, its shared allocation cursor is no larger than the arena size, and every level's measured arena satisfies its capacity bound. These facts supply the parser-side premises for physical separation arguments.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter

namespace DynApproxIdx.Main.NativeGoodPreparedParseFrameImageFacts
open NativeParseLevelsNoLetter NativeParseLevels NativeMeasuredSplice
open NativeNumericFormation

/-- A nonempty persistent parse image bounds its shared cursor by the arena size and supplies
the per-level arena capacity facts used by the standard-layout separation argument. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → FixedScaleController.PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s : RangeTree.RAM.NatState),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    0 < H → top ≤ U ∧ (∀ l, l < H → Enough (arenaAt ops arenas l))

end DynApproxIdx.Main.NativeGoodPreparedParseFrameImageFacts


