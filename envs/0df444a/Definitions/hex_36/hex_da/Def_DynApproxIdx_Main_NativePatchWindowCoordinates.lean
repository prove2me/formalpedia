-- Prove2me | Definitions.hex_36.hex_da.Def_DynApproxIdx_Main_NativePatchWindowCoordinates
-- name    : DynApproxIdx_Main_NativePatchWindowCoordinates
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T09:28:14.854013+00:00
-- url     : https://prove2.me/theorems/36da6411-f34a-5026-a43e-1aebbcb1312c
-- title:
--   Coordinates of a semantic patch window
-- statement:
--   Any local parse patch that transforms one token sequence into another determines the exact shared prefix and suffix, the old and new window bounds, and the length change.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, connecting the localized parse patch to its physical patch-window coordinates.

import Definitions.hex_61.hex_55.Def_DynApproxIdx_Main_LocalParseSplice

namespace DynApproxIdx.Main.NativePatchWindowCoordinates
open LocalParseSplice MeasuredSequence MeasuredParseEndpoints

/-- A semantic local patch exposes the exact shared prefix and suffix coordinates of its
old and new windows. These are the coordinates consumed by the physical patch-window loader. -/
def Spec : Prop :=
  ∀ (p : Patch) (x y : Tokens),
    applies p x y →
      ∃ (pre suf : Tokens),
        pre.length = p.start ∧
        x = pre ++ p.old ++ suf ∧
        y = pre ++ p.new ++ suf ∧
        x.take p.start = pre ∧
        y.take p.start = pre ∧
        x.drop (p.start + p.old.length) = suf ∧
        y.drop (p.start + p.new.length) = suf ∧
        p.start + p.old.length ≤ x.length ∧
        p.start + p.new.length ≤ y.length ∧
        y.length + p.old.length = x.length + p.new.length

end DynApproxIdx.Main.NativePatchWindowCoordinates


