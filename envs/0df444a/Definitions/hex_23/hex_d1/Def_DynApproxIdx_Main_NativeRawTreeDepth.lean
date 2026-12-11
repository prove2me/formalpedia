-- Prove2me | Definitions.hex_23.hex_d1.Def_DynApproxIdx_Main_NativeRawTreeDepth
-- name    : DynApproxIdx_Main_NativeRawTreeDepth
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:21:41.897686+00:00
-- url     : https://prove2.me/theorems/23d11a6e-fae7-5bf4-81fc-a395c6452fe9
-- title:
--   Depth of the encoded raw base tree
-- statement:
--   The binary encoding of a sound raw base tree has depth at most twice the base-two logarithm of its leaf count plus one.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6b.hex_15.Def_DynApproxIdx_Main_NativeRawBaseEditMeaning

namespace DynApproxIdx.Main.NativeRawTreeDepth
open SignatureArena OrderedNameTable MeasuredSequence
open NativeLetterIngress (treeDepth)

/-- The binary encoding of a sound raw base tree has depth at most twice the logarithm of its
leaf count. -/
def Spec : Prop :=
  ∀ x : Table,Sound orderOps x → treeDepth (x.map encode) ≤ 2*Nat.log 2 (optCount x+1)
end DynApproxIdx.Main.NativeRawTreeDepth


