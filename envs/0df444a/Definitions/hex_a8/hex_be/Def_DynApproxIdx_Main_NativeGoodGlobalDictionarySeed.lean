-- Prove2me | Definitions.hex_a8.hex_be.Def_DynApproxIdx_Main_NativeGoodGlobalDictionarySeed
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionarySeed
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T06:54:40.012416+00:00
-- url     : https://prove2.me/theorems/a8be0466-50ca-5f41-ae34-e15e4e7cc3f7
-- title:
--   The initialized machine seeds an empty persistent global name dictionary
-- statement:
--   The initialization header stores the arena radix and permanent allocation cursor, sets the global dictionary root to null, and thereby represents an empty modeled name dictionary with no reachable source records. This is the base case for the persistent dictionary invariant maintained by edit publication.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Initialization invariant in the proof of Theorem 1.1.

import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage

namespace DynApproxIdx.Main.NativeGoodGlobalDictionarySeed
open FixedScaleController NumericParsePass OrderedNameTable SignatureArena SignatureProvenance
open RangeTree.RAM

/-- Initialization gives the persistent global name dictionary its empty-table seed:
header fields contain the arena radix and cursor, root is null, and the empty table
is modeled with no reachable source records. -/
def Spec : Prop :=
  ∀ (w b power k scale σ : ℕ) (z : DynBrooks.Config w),
    FixedScaleController.Initialized b power k scale
      (FixedScaleController.observe (DynApproxIdx.Main.initConfig w [k, scale]))
      (FixedScaleController.observe z) →
    let U := FixedScaleController.arenaSize b power scale
    let top := FixedScaleController.firstSource b scale
    (FixedScaleController.observe z).mem (FixedScaleController.header + 8) = top ∧
    (FixedScaleController.observe z).mem (FixedScaleController.header + 9) = 0 ∧
    (FixedScaleController.observe z).mem (FixedScaleController.header + 10) = U ∧
    SignatureArena.optionPlaced U (RangeTree.RAM.cap σ) top
      (FixedScaleController.observe z) (FixedScaleController.header + 9) none ∧
    NumericParsePass.models none [] ∧
    ∀ i ∈ SignatureProvenance.optional (FixedScaleController.observe z)
      (FixedScaleController.header + 9) none, 160 ≤ i

end DynApproxIdx.Main.NativeGoodGlobalDictionarySeed


