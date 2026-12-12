-- Prove2me | Definitions.hex_f8.hex_99.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterFrame
-- name    : DynApproxIdx_Main_NativeParseLevelsNoLetterFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T06:12:13.930708+00:00
-- url     : https://prove2.me/theorems/f8995df8-c860-51d3-a3d2-982458d75dc8
-- title:
--   Frame stability of the strengthened parse image
-- statement:
--   A persistent parse image with sound level trees and no letter keys is determined by the directory, measured records, and companion cells it uses. If a memory transition preserves those cells, it preserves the strengthened image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; persistence of the parse image under a stable memory frame.

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_d3.hex_c2.Def_DynApproxIdx_Main_NativeParseLevelsFrame

namespace DynApproxIdx.Main.NativeParseLevelsNoLetterFrame
open FixedScaleController DirectoryParseRepair NativeNumericFormation
open NativeParseLevels NativeParseLevelsNoLetter
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable MeasuredSpliceCompanion

/-- The sound physical parse image and its non-letter-key invariant depend only on the
directory, record, and companion cells used by the parse image. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s d : NatState),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    (∀ c, D ≤ c → c < top → d.mem c = s.mem c) →
    (∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      d.mem (base (arenaAt ops arenas l).C q+k) = s.mem (base (arenaAt ops arenas l).C q+k)) →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names d

end DynApproxIdx.Main.NativeParseLevelsNoLetterFrame


