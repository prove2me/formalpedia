-- Prove2me | Definitions.hex_c2.hex_46.Def_DynApproxIdx_Main_NativeConcretePublishedCommonVocabulary
-- name    : DynApproxIdx_Main_NativeConcretePublishedCommonVocabulary
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:57:47.919619+00:00
-- url     : https://prove2.me/theorems/c246cc48-ef12-596c-b7d4-098f86142e1e
-- title:
--   Decode paired replacement rows in the final vocabulary
-- statement:
--   Paired patch publication extends the middle vocabulary by a suffix when constructing the new vocabulary. Therefore every old-side packed identifier keeps its spelling in the final vocabulary, and both concrete physical row lists decode to their intended old and new patch words there.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing paired patch publication and vocabulary extension invariants.

import Definitions.hex_92.hex_5e.Def_DynApproxIdx_Main_NativeConcretePublishedPlanRows
import Definitions.hex_9b.hex_bb.Def_DynApproxIdx_Main_NativeConcreteRowsDecodeSpelling

namespace DynApproxIdx.Main.NativeConcretePublishedCommonVocabulary
open NativeConcretePublishedPlanRows NativeConcretePlanPatchRows NativeConcreteRowsDecodeSpelling
open NativeExecuteEditLayer NativeFinishEditPatch NativeReplacementTree NativeFaithfulExtend
open NumericParsePass

/-- After paired publication, both concrete row arrays can be decoded in the final vocabulary:
the old-side spelling survives the vocabulary extension from the middle table to the new table. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (p : Plan) (so sn wo wn root : ℕ)
    (Lmid Lnew : List ParseSymbol) (s d : DynBrooks.Config bits),
    Emitted p (p.relay so sn Lmid Lnew) wo wn root s d →
    (oldRows p).map (fun r => vocDec Lnew r.2) = p.patch.old ∧
    (newRows p).map (fun r => vocDec Lnew r.2) = p.patch.new

end DynApproxIdx.Main.NativeConcretePublishedCommonVocabulary


