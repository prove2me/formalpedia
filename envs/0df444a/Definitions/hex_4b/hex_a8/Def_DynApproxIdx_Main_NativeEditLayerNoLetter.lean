-- Prove2me | Definitions.hex_4b.hex_a8.Def_DynApproxIdx_Main_NativeEditLayerNoLetter
-- name    : DynApproxIdx_Main_NativeEditLayerNoLetter
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T21:46:50.641202+00:00
-- url     : https://prove2.me/theorems/4ba81824-fb2d-54fb-b13a-36b20c81ab8e
-- title:
--   Non-letter labels persist through one local parse splice
-- statement:
--   Let a parse dictionary be a sound measured sequence whose labels are restricted to power and pair keys. Replacing a contiguous region by the emitted replacement tree preserves this restriction, because every newly built replacement entry has a power or pair label and the splice keeps the untouched prefix and suffix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
import Definitions.hex_df.hex_2a.Def_DynApproxIdx_Main_NativeCompanionReplay

namespace DynApproxIdx.Main.NativeEditLayerNoLetter
open NativeExecuteEditLayer NativeReplacementTree OrderedNameTable MeasuredSequence NativeCompanionReplay

def NoLetter (x : Table) : Prop := ∀ e∈flatten x,labelAllowed e.1

def Spec : Prop :=
  ∀ p : Plan, Sound orderOps p.current.original → NoLetter p.current.original →
    NoLetter p.current.result
end DynApproxIdx.Main.NativeEditLayerNoLetter


