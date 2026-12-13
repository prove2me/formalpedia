-- Prove2me | Definitions.hex_29.hex_44.Def_DynApproxIdx_Main_NativeGoodPreparedIndexedDecoderRebase
-- name    : DynApproxIdx_Main_NativeGoodPreparedIndexedDecoderRebase
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T04:09:01.1369+00:00
-- url     : https://prove2.me/theorems/2944e131-3f1a-5b07-94e1-f6d72cd89eb2
-- title:
--   Rebase a decoder from a modeled vocabulary using canonical names
-- statement:
--   If a level-zero dictionary is modeled by a duplicate-free vocabulary and the old name map is its canonical index map, every identifier referenced by a faithful parse context is in range. Faithfulness then identifies its decoded symbol in the vocabulary. Extending the vocabulary can safely rebase the decoder while preserving old contexts and sequences and decoding the newly named ingress identifier correctly.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing canonical vocabulary and faithful parse-context invariants.

import Definitions.hex_29.hex_74.Def_DynApproxIdx_Main_NativeGoodPreparedDecoderRebase
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeGoodPreparedIndexedDecoderRebase
open NativeGoodPreparedDecoderRebase NativeParseLevelsNoLetter NativeFaithfulExtend
open NativeEditFringes DualPatchFringes OrderedNameTable NativeNumericFormation

/-- Rebase from an old canonical name map using only the modeled table's identifier bounds.
Faithfulness and vocabulary injectivity identify every old referenced identifier's symbol. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H top U : ℕ) (rows : ℕ → FixedScaleController.PassRow)
    (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (state : RangeTree.RAM.NatState) (L L' : List ParseSymbol) (id : ℕ)
    (char : ParseSymbol),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names state →
    0 < H → NumericParsePass.models (xs 0) L → L.Nodup →
    names 0 = NativeFaithfulExtend.vocName L →
    L <+: L' → L'[id]? = some char →
    ∃ decs' names',
      ImageWithNoLetter ops arenas D H top U rows xs dones decs' names' state ∧
      decs' 0 id = char ∧
      ∀ j, j < H →
        NativeEditFringes.sequence (decs' j) (DualPatchFringes.form (xs j)) =
          NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))

end DynApproxIdx.Main.NativeGoodPreparedIndexedDecoderRebase


