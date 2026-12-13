-- Prove2me | Definitions.hex_ec.hex_f4.Def_DynApproxIdx_Main_NativeGoodPreparedModeledDecoderRebase
-- name    : DynApproxIdx_Main_NativeGoodPreparedModeledDecoderRebase
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T04:01:47.941572+00:00
-- url     : https://prove2.me/theorems/ecf45072-c484-5869-8182-e4ab80a0d851
-- title:
--   Derive safe decoder rebasing from a modeled vocabulary
-- statement:
--   When a level-zero dictionary is modeled by the old ordered vocabulary and uses its canonical decoder and names, every identifier in an encoded parse context refers to a symbol of that vocabulary. Extending the vocabulary therefore supports the decoder rebase that preserves all old parse contexts and sequences while decoding the named ingress identifier to its new symbol.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing canonical vocabulary and faithful parse-context invariants.

import Definitions.hex_29.hex_74.Def_DynApproxIdx_Main_NativeGoodPreparedDecoderRebase
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeGoodPreparedModeledDecoderRebase
open NativeGoodPreparedDecoderRebase NativeParseLevelsNoLetter NativeFaithfulExtend
open NativeNumericFormation NativeParseLevels NativeEditFringes DualPatchFringes
open OrderedNameTable SignatureArena MeasuredSequence

/-- Rebase a canonical level-zero decoder from a modeled vocabulary, deriving the required
old-reference range condition from the dictionary model rather than assuming it separately. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H top U : ℕ) (rows : ℕ → FixedScaleController.PassRow)
    (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (state : RangeTree.RAM.NatState) (L L' : List ParseSymbol) (id : ℕ)
    (char : ParseSymbol),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names state →
    NumericParsePass.models (xs 0) L →
    decs 0 = vocDec L → names 0 = vocName L →
    L <+: L' → L'[id]? = some char →
    ∃ decs' names',
      ImageWithNoLetter ops arenas D H top U rows xs dones decs' names' state ∧
      decs' 0 id = char ∧
      ∀ j, j < H →
        NativeEditFringes.sequence (decs' j) (DualPatchFringes.form (xs j)) =
          NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))

end DynApproxIdx.Main.NativeGoodPreparedModeledDecoderRebase


