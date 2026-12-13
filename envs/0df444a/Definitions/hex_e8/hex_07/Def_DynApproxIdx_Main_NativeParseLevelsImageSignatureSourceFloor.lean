-- Prove2me | Definitions.hex_e8.hex_07.Def_DynApproxIdx_Main_NativeParseLevelsImageSignatureSourceFloor
-- name    : DynApproxIdx_Main_NativeParseLevelsImageSignatureSourceFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T05:33:58.316391+00:00
-- url     : https://prove2.me/theorems/e8078ea3-0c06-5374-9f53-b51235fba8a2
-- title:
--   Parse images satisfy the signature source floor
-- statement:
--   In a persistent parse image, every signature reachable from a level's dictionary tree is among that level's records marked done. The high-water invariant therefore implies that every reachable signature lies above the parse directory's source floor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse-tree memory layout and per-mode high-water invariant.

import Definitions.hex_f0.hex_2d.Def_DynApproxIdx_Main_NativeParseLevels
import Definitions.hex_d4.hex_17.Def_DynApproxIdx_Main_NativeTreeNodesDone

namespace DynApproxIdx.Main.NativeParseLevelsImageSignatureSourceFloor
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
        minSource D H ≤ p

end DynApproxIdx.Main.NativeParseLevelsImageSignatureSourceFloor


