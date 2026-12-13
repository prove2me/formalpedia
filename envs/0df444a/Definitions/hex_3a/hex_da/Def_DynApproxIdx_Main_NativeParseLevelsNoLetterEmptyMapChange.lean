-- Prove2me | Definitions.hex_3a.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterEmptyMapChange
-- name    : DynApproxIdx_Main_NativeParseLevelsNoLetterEmptyMapChange
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T14:25:15.339823+00:00
-- url     : https://prove2.me/theorems/3ada2012-3834-5f35-8719-4daf85dcbc59
-- title:
--   Canonical maps can replace arbitrary maps for empty parse tables
-- statement:
--   If every stored parse table is empty, replacing its decoder and namer functions with the canonical maps for the empty vocabulary preserves the parse image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeParseLevelsNoLetterEmptyMapChange
open NativeParseLevelsNoLetter NativeParseLevelsSoundAdvance NativeParseLevels
open OrderedNameTable NativeFaithfulExtend NativeNumericFormation

/-- On an empty parse hierarchy, decoder and namer functions can be chosen canonically without
changing the physical parse image. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H top U : ℕ) (rows : ℕ → FixedScaleController.PassRow)
    (dones : NativeNumericFormation.Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (s : RangeTree.RAM.NatState),
    ImageWithNoLetter ops arenas D H top U rows (fun _ => none) dones decs names s →
    ImageWithNoLetter ops arenas D H top U rows (fun _ => none) dones
      (fun _ => vocDec []) (fun _ => vocName []) s

end DynApproxIdx.Main.NativeParseLevelsNoLetterEmptyMapChange


