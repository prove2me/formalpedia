-- Prove2me | Definitions.hex_45.hex_b0.Def_DynApproxIdx_Main_NativeEditLayerResultSound
-- name    : DynApproxIdx_Main_NativeEditLayerResultSound
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T15:37:17.420485+00:00
-- url     : https://prove2.me/theorems/45b07ab4-d0b7-5c31-bbe6-67194457e637
-- title:
--   Soundness preservation for a local edit layer
-- statement:
--   For a parse level whose current ordered-name tree is sound, the local edit result remains sound when its replacement is built from the layer's rows. This supplies the structural tree invariant needed to prepare the next parse level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
import Definitions.hex_9a.hex_ad.Def_DynApproxIdx_Main_NativeFaithfulRows

namespace DynApproxIdx.Main.NativeEditLayerResultSound
open NativeExecuteEditLayer NativeReplacementTree OrderedNameTable MeasuredSequence

/-- Replacing a sound parse tree by the replacement tree built from any emitted rows preserves
the ordered-name-tree shape invariant required by the next parse level. -/
def Spec : Prop :=
  ∀ (p : Plan), Sound orderOps p.current.original → Sound orderOps p.current.result
end DynApproxIdx.Main.NativeEditLayerResultSound


