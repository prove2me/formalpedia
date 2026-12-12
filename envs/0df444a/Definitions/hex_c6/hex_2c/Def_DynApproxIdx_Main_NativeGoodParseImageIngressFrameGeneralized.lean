-- Prove2me | Definitions.hex_c6.hex_2c.Def_DynApproxIdx_Main_NativeGoodParseImageIngressFrameGeneralized
-- name    : DynApproxIdx_Main_NativeGoodParseImageIngressFrameGeneralized
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T15:58:19.002819+00:00
-- url     : https://prove2.me/theorems/c62cfb8e-2055-52ba-b09a-2aad5e5b4e83
-- title:
--   The good-edit ingress frame separates parse and fallback sizes
-- statement:
--   The good-edit setup prefix writes only scalar cells below address 160. It therefore preserves a parse image whose directory and companion planes begin at or above 160, regardless of the distinct fallback allocation size used by the setup program.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_b7.hex_a1.Def_DynApproxIdx_Main_NativeGoodEditIngressProgram
import Definitions.hex_f8.hex_99.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterFrame

namespace DynApproxIdx.Main.NativeGoodParseImageIngressFrameGeneralized
open NativeGoodEditIngressProgram NativeParseLevelsNoLetterFrame NativeParseLevelsNoLetter
open NativeParseLevels NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- The temporary good-edit register prefix has an allocation parameter separate from the
parse arena size. All its writes are below 160, while the initialized parse image starts at 160. -/
def Spec : Prop :=
  ∀ (R parseU setupU inv : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d : NatState),
    ImageWithNoLetter ops arenas D H top parseU rows xs dones decs names s →
    160 ≤ parseU →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    BEval R (NativeGoodEditIngressProgram.program setupU inv) s 5 d →
    ImageWithNoLetter ops arenas D H top parseU rows xs dones decs names d

end DynApproxIdx.Main.NativeGoodParseImageIngressFrameGeneralized


