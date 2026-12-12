-- Prove2me | Definitions.hex_e7.hex_af.Def_DynApproxIdx_Main_NativeGoodPreparedFirstPatchWindow
-- name    : DynApproxIdx_Main_NativeGoodPreparedFirstPatchWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T10:02:15.033487+00:00
-- url     : https://prove2.me/theorems/e7af8c9e-1b36-57ce-b091-0866f8391c40
-- title:
--   The first prepared parse patch window
-- statement:
--   At the first parse level, the old and new texts share an unchanged prefix and suffix around the one-character edit. The prepared RAM buffers store the corresponding old and new windows as repeated identifier, unit-width, zero-side triples.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, connecting the prepared raw edit buffers to the level-zero semantic parse patch.

import Definitions.hex_8e.hex_65.Def_DynApproxIdx_Main_NativeGoodPreparedRawPatchWindow
import Definitions.hex_91.hex_2e.Def_DynApproxIdx_Main_NativeGoodPreparedPatchWindows

namespace DynApproxIdx.Main.NativeGoodPreparedFirstPatchWindow
open NativeGoodTextImage NativeGoodPreparedRawPatchWindow NativeGoodPreparedPatchWindows
open NativeLetterIngress NativeStartEditDirectory NativeGoodTextPatchSchedule
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable LocalParseSplice

/-- At level zero, the prepared raw RAM buffers encode exactly the old and new one-letter
windows that the semantic parse schedule places between the same unchanged prefix and suffix. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : NativeNumericFormation.Pass → NativeMeasuredSplice.Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
      (L : List ParseSymbol) (e : NativeLetterIngress.Edit)
      (s u d : RangeTree.RAM.NatState) (words : ℕ) (L' : List ParseSymbol),
      NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L' →
      ∃ (pre suf : List ParseSymbol),
        levelText ops (ts.map ParseSymbol.letter) 0 =
          pre ++ List.replicate e.oldLength (ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)) ++ suf ∧
        levelText ops (((e.operation i).apply ts).map ParseSymbol.letter) 0 =
          pre ++ List.replicate e.newLength (ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)) ++ suf ∧
        NativeNumericFormation.wordsAt d.mem bo
          (List.flatten (List.replicate e.oldLength [u.mem 56, 1, 0])) ∧
        NativeNumericFormation.wordsAt d.mem bn
          (List.flatten (List.replicate e.newLength [u.mem 56, 1, 0]) )

end DynApproxIdx.Main.NativeGoodPreparedFirstPatchWindow


