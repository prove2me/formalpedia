-- Prove2me | Definitions.hex_f1.hex_b4.Def_DynApproxIdx_Main_NativeGoodEmptyCanonicalWindow
-- name    : DynApproxIdx_Main_NativeGoodEmptyCanonicalWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T15:26:11.751416+00:00
-- url     : https://prove2.me/theorems/f1b41644-f286-5df5-9be0-fed9f8f2d427
-- title:
--   The first empty-text edit has a canonical prepared window
-- statement:
--   Starting from the maintained image of the empty text and the actual prepared insertion, the level-zero edit windows share empty context. The ingress assigns the inserted letter a duplicate-free vocabulary index, which supplies the canonical name map and the prepared old/new RAM words even though the initial raw vocabulary was empty.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_14.hex_7f.Def_DynApproxIdx_Main_NativeGoodCanonicalEditStartPrepared
import Definitions.hex_44.hex_3b.Def_DynApproxIdx_Main_NativeGoodPreparedCanonicalWindowWords
import Definitions.hex_e7.hex_af.Def_DynApproxIdx_Main_NativeGoodPreparedFirstPatchWindow

namespace DynApproxIdx.Main.NativeGoodEmptyCanonicalWindow
open NativeGoodCanonicalEditStartPrepared NativeGoodTextImage
open NativeGoodPreparedCanonicalWindowWords NativeGoodPreparedFirstPatchWindow
open NativeLetterIngress NativeStartEditDirectory NativeNumericFormation
open OrderedNameTable LocalParseSplice
open RangeTree.RAM

/-- A first prepared insertion into the empty text has a canonical level-zero semantic window,
even though the raw fallback vocabulary is initially empty. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H U ops arenas [] [] coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (e : NativeLetterIngress.Edit)
      (s u d : NatState) (words : ℕ) (L' : List ParseSymbol),
      NativeStartEditDirectory.Prepared R B top wb bo bn row rb i
        (none : OrderedNameTable.Table) [] e [] s u d words L' →
      ∀ (parseNames : ℕ → ParseSymbol → ℕ),
        NativeGoodCanonicalEditStartPrepared.WindowResult ops [] [] parseNames e i bo bn u d L'

end DynApproxIdx.Main.NativeGoodEmptyCanonicalWindow


