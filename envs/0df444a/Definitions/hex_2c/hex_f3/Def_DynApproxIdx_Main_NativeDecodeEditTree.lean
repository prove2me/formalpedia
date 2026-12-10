-- Prove2me | Definitions.hex_2c.hex_f3.Def_DynApproxIdx_Main_NativeDecodeEditTree
-- name    : DynApproxIdx_Main_NativeDecodeEditTree
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:37:04.454356+00:00
-- url     : https://prove2.me/theorems/2cf3397d-884a-508c-b9ce-08523076e3da
-- title:
--   Decode the measured sequence used by the physical edit
-- statement:
--   Relabelling an ordered measured tree by canonical signatures agrees with the token order obtained by decoding its RAM tree representation and establishes alignment of the one-layer edit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_63.hex_e2.Def_DynApproxIdx_Main_NativeEditLayerMeaning

namespace DynApproxIdx.Main.NativeDecodeEditTree
open DynBrooks NativeExecuteEditLayer NativeFinishEditPatch MeasuredSequence MeasuredParseEndpoints OrderedNameTable NativeEditLayerMeaning

def Spec := (∀ (p : Plan) (tree : Table),Sound orderOps tree → Sound (ops p.op) (asMeasured p tree) ∧
  flatten (asMeasured p tree)=NativeEditFringes.sequence p.decode (DualPatchFringes.form tree)) ∧
  ∀ (p : Plan) (edit : LocalParseSplice.Patch),Sound orderOps p.current.original →
    p.current.cut=edit.start → p.beforeTokens=edit.old → p.afterTokens=edit.new →
    p.before.length=edit.old.length → p.current.remove=edit.old.length → p.current.rows.map (fun r=>p.decode r.2)=edit.new → Aligned p edit
end DynApproxIdx.Main.NativeDecodeEditTree


