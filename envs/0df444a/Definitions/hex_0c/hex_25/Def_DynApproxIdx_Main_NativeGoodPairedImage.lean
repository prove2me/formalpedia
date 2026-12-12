-- Prove2me | Definitions.hex_0c.hex_25.Def_DynApproxIdx_Main_NativeGoodPairedImage
-- name    : DynApproxIdx_Main_NativeGoodPairedImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T06:17:41.393632+00:00
-- url     : https://prove2.me/theorems/0c25c92c-9537-52b7-9a62-350367260d47
-- title:
--   A good-mode image carrying fallback and parse structure
-- statement:
--   The structural part of a good-mode image retains the raw fallback text state and a sound persistent parse hierarchy with non-letter dictionary keys and ready high-water marks. This records the two memory views that an update handler must keep available.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; fast-path state and exact fallback state.

import Definitions.hex_64.hex_5f.Def_DynApproxIdx_Main_NativeGoodFallbackImage
import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter

namespace DynApproxIdx.Main.NativeGoodPairedImage
open FixedScaleController DirectoryParseRepair NativeNumericFormation
open NativeGoodFallbackImage NativeParseLevelsNoLetter
open NativeDirectFixedScaleInvariant
open RangeTree.RAM

/-- View a word-RAM memory as the natural-number memory state used by the parse invariant. -/
def state {w : ℕ} (m : ℕ → BitVec w) : NatState :=
  ⟨fun i => (m i).toNat, [], []⟩

/-- Structural part of a good-mode image: retain the exact raw fallback image while also
carrying a sound persistent parse hierarchy with non-letter keys and ready high-water marks. -/
def Image (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) : NativeDirectFixedScaleInvariant.Image w :=
  fun es ts coins m =>
    NativeGoodFallbackImage.image sc M X E N C es ts coins m ∧
    ∃ (top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state m) ∧
      ∀ mo, highReady (minSource D H) (dones mo)

def StableSpec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena),
    NativeDirectFixedScaleInvariant.Stable (Image w sc M X E N C D H U ops arenas)

end DynApproxIdx.Main.NativeGoodPairedImage


