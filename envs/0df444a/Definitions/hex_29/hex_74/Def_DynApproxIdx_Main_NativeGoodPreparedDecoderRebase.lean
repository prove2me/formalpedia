-- Prove2me | Definitions.hex_29.hex_74.Def_DynApproxIdx_Main_NativeGoodPreparedDecoderRebase
-- name    : DynApproxIdx_Main_NativeGoodPreparedDecoderRebase
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T03:52:14.345878+00:00
-- url     : https://prove2.me/theorems/297479bf-41ac-5085-b2d1-ae7c4c3eb2c6
-- title:
--   Rebase a faithful parse image to a newly extended ingress vocabulary
-- statement:
--   If every identifier referenced by the old level-zero parse trees decodes to a symbol in the old vocabulary, and the level-zero name map is canonical there, extending the vocabulary canonically permits rebasing the level-zero decoder to the extended vocabulary. Every old referenced identifier keeps its decoded symbol and faithful context, while the named ingress identifier decodes to its new symbol; all level sequences are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing letter ingress, canonical ordered-name tables, and faithful parse-context invariants.

import Definitions.hex_eb.hex_52.Def_DynApproxIdx_Main_NativeGoodPreparedNameExtension
import Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds

namespace DynApproxIdx.Main.NativeGoodPreparedDecoderRebase
open NativeGoodPreparedPatchScheduleBounds NativeGoodTextImage NativeParseLevelsNoLetter
open NativeLetterIngress NativeStartEditDirectory NativeGoodPreparedNameExtension
open NativeEditFringes DualPatchFringes PreparedParseContexts SignatureArena
open OrderedNameTable NativeNumericFormation

/-- Whether a physical context contains a reference to a vocabulary identifier. -/
def Uses (id : ℕ) : Bin → Prop
  | .tip _ n => n = id
  | .fork _ a b => Uses id a ∨ Uses id b

/-- Rebase level zero's decoder to the ingress vocabulary. Every identifier referenced by an
old level-zero tree must already decode to a symbol in the old vocabulary. The canonical names
then force the rebased decoder to agree on every old reference, while making the ingress ID
decode to the newly named letter. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H top U : ℕ) (rows : ℕ → FixedScaleController.PassRow)
    (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (state : RangeTree.RAM.NatState) (L L' : List ParseSymbol) (id : ℕ)
    (char : ParseSymbol),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names state →
    L <+: L' →
    (∀ x, x ∈ L → names 0 x = L.idxOf x) →
    (∀ t, t ∈ xs 0 → ∀ q, Uses q (SignatureArena.encode t) → decs 0 q ∈ L) →
    L'[id]? = some char →
    ∃ decs' names',
      ImageWithNoLetter ops arenas D H top U rows xs dones decs' names' state ∧
      decs' 0 id = char ∧
      ∀ j, j < H →
        NativeEditFringes.sequence (decs' j) (DualPatchFringes.form (xs j)) =
          NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))

end DynApproxIdx.Main.NativeGoodPreparedDecoderRebase


