-- Prove2me | Definitions.hex_1a.hex_e5.Def_DynApproxIdx_Main_NativeGoodPreparedEmptyDecoderRebase
-- name    : DynApproxIdx_Main_NativeGoodPreparedEmptyDecoderRebase
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T04:52:21.272523+00:00
-- url     : https://prove2.me/theorems/1ae51057-e84a-56aa-ae4d-4341c66253c1
-- title:
--   Empty level-zero decoder rebase for first ingress
-- statement:
--   For a persistent parse image with an empty level-zero table, the decoder and name maps can be rebased to include a newly named ingress symbol while preserving all represented parse-level strings; no prior vocabulary model or canonical naming facts are needed because there are no old level-zero references.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission, parse hierarchy initialization and update sections.

import Definitions.hex_29.hex_74.Def_DynApproxIdx_Main_NativeGoodPreparedDecoderRebase

namespace DynApproxIdx.Main.NativeGoodPreparedEmptyDecoderRebase
open NativeGoodPreparedDecoderRebase NativeParseLevelsNoLetter NativeNumericFormation
open FixedScaleController OrderedNameTable

/-- When level zero is empty, decoder rebasing for a newly named ingress symbol needs no
vocabulary model or canonical-name assumptions: both old-reference obligations are vacuous. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H top U : ℕ) (rows : ℕ → FixedScaleController.PassRow)
    (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (state : RangeTree.RAM.NatState) (L' : List ParseSymbol) (id : ℕ)
    (char : ParseSymbol),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names state →
    xs 0 = none → [] <+: L' → L'[id]? = some char →
    ∃ decs' names',
      ImageWithNoLetter ops arenas D H top U rows xs dones decs' names' state ∧
      decs' 0 id = char ∧
      ∀ j, j < H →
        NativeEditFringes.sequence (decs' j) (DualPatchFringes.form (xs j)) =
          NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))

end DynApproxIdx.Main.NativeGoodPreparedEmptyDecoderRebase


