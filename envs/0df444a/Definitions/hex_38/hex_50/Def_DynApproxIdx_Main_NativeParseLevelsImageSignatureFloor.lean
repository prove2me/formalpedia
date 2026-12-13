-- Prove2me | Definitions.hex_38.hex_50.Def_DynApproxIdx_Main_NativeParseLevelsImageSignatureFloor
-- name    : DynApproxIdx_Main_NativeParseLevelsImageSignatureFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T05:30:00.923541+00:00
-- url     : https://prove2.me/theorems/38500943-c60e-5471-b477-9978045204a9
-- title:
--   Reachable parse signatures stay above the source floor
-- statement:
--   In a persistent parse image, every signature reachable from a level's stored parse tree is among that level's placed records. The high-water invariant therefore puts every such signature at or above the source floor, which lies above cell 160.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse-tree memory layout and high-water invariant.

import Definitions.hex_f0.hex_2d.Def_DynApproxIdx_Main_NativeParseLevels
import Definitions.hex_d4.hex_17.Def_DynApproxIdx_Main_NativeTreeNodesDone

namespace DynApproxIdx.Main.NativeParseLevelsImageSignatureFloor
open FixedScaleController DirectoryParseRepair NativeParseLevels NativeTreeNodesDone
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable RangeTree.RAM
open SignatureArena SignatureProvenance

/-- Every signature reachable from a level's stored parse tree is one of that level's
high-water records, so the persistent image places it above the directory source floor. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState),
    Image ops arenas D H top U rows xs dones decs names s →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    ∀ j, j < H →
      ∀ p ∈ SignatureProvenance.optional s (rowAddress D j) (xs j),
        160 ≤ p

end DynApproxIdx.Main.NativeParseLevelsImageSignatureFloor


