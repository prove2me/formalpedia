-- Prove2me | Definitions.hex_1a.hex_23.Def_DynApproxIdx_Main_NativeConcretePlanRowsRealizePatch
-- name    : DynApproxIdx_Main_NativeConcretePlanRowsRealizePatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:32:51.979789+00:00
-- url     : https://prove2.me/theorems/1a2350b6-6cfb-5c2a-98b9-088487b153c1
-- title:
--   Decode concrete plan rows as localized patch tokens
-- statement:
--   For a paired edit plan, the concrete old rows and new rows recover exactly the old and new token sequences of the localized parse patch, provided the packed handles spell those sequences. The new-side handles are interpreted in the vocabulary after old-side publication.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing paired patch plan and ordered-name vocabulary representation.

import Definitions.hex_bc.hex_a8.Def_DynApproxIdx_Main_NativeConcretePlanPatchRows
import Definitions.hex_63.hex_e2.Def_DynApproxIdx_Main_NativeEditLayerMeaning
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeConcretePlanRowsRealizePatch
open NativeConcretePlanPatchRows NativeExecuteEditLayer NativeExecutePatchPair
open NativeReplacementTree NumericParsePass

/-- The old and new physical row arrays decode to the two token lists of the plan's localized
parse patch whenever the paired publication spelling facts hold. -/
def Spec : Prop :=
  ∀ (p : Plan) (Lold Lnew : List ParseSymbol),
    p.patch.old = p.left.target p.edges → p.patch.new = p.right.target p.edges →
    NumericParsePass.spells Lold
      (NumericParsePass.pack p.dictionary (p.left.rows p.edges p.current.sides)).1 p.patch.old →
    NumericParsePass.spells Lnew
      (NumericParsePass.pack p.middleTable (p.right.rows p.edges p.current.sides)).1 p.patch.new →
    (oldRows p).map (fun r => (NativeFaithfulExtend.vocDec Lold) r.2) = p.patch.old ∧
    (newRows p).map (fun r => (NativeFaithfulExtend.vocDec Lnew) r.2) = p.patch.new

end DynApproxIdx.Main.NativeConcretePlanRowsRealizePatch


