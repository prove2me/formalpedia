-- Prove2me | Definitions.hex_63.hex_e2.Def_DynApproxIdx_Main_NativeEditLayerMeaning
-- name    : DynApproxIdx_Main_NativeEditLayerMeaning
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:36:08.744968+00:00
-- url     : https://prove2.me/theorems/63e2bcfb-d2e5-5bc6-8fd0-8db03bb20fe1
-- title:
--   Relate the physical edit plan to one abstract recompression step
-- statement:
--   The measured parent patch equals the abstract lift from the retained prefix and suffix. The committed row is the abstract splice. Each side of the patch grows by at most two parent tokens.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_75.hex_04.Def_DynApproxIdx_Main_NativeEditDirectoryStep
import Definitions.hex_60.hex_5c.Def_DynApproxIdx_Main_MeasuredSequenceRelabelling

namespace DynApproxIdx.Main.NativeEditLayerMeaning
open DynBrooks NativeExecuteEditLayer NativeFinishEditPatch MeasuredSequence MeasuredParseEndpoints

def asMeasured (p : Plan) (tree : OrderedNameTable.Table) :=
  MeasuredSequenceRelabelling.seq (ops p.op) (fun v : OrderedNameTable.Entry=>p.decode v.2) tree

def Aligned (p : Plan) (edit : LocalParseSplice.Patch) :=
  let a:=p.current
  let t:=asMeasured p a.original
  Sound (ops p.op) t ∧ flatten t=NativeEditFringes.sequence p.decode (DualPatchFringes.form a.original) ∧
  a.cut=edit.start ∧ p.beforeTokens=edit.old ∧ p.afterTokens=edit.new ∧ p.before.length=edit.old.length ∧ a.remove=edit.old.length ∧
  a.rows.map (fun r=>p.decode r.2)=edit.new

def Spec := ∀ (p : Plan) (edit : LocalParseSplice.Patch), Aligned p edit →
  let a:=p.current
  let t:=asMeasured p a.original
  let step:=LocalParseSplice.levelStep p.op t edit
  p.patch=step.2 ∧ asMeasured p a.result=step.1 ∧
  (∀ x y,LocalParseSplice.applies edit x y → x=flatten t →
    p.patch.old.length ≤ edit.old.length+2 ∧ p.patch.new.length ≤ edit.new.length+2 ∧
    LocalParseSplice.applies p.patch (p.op.apply x) (p.op.apply y))
end DynApproxIdx.Main.NativeEditLayerMeaning


