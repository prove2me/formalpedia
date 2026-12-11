-- Prove2me | Definitions.hex_f7.hex_5d.Def_DynApproxIdx_Main_MajorityReferencePermutation
-- name    : DynApproxIdx_Main_MajorityReferencePermutation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:38.015184+00:00
-- url     : https://prove2.me/theorems/f75d71d0-812b-590f-95b8-193200ab68a4
-- title:
--   Prove the compact majority reference is independent of row order
-- statement:
--   Permuting catalog rows preserves the selected majority word, including its stopping point. This lets the RAM search a sorted view while retaining the original catalog order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_7c.hex_aa.Def_DynApproxIdx_Main_MajorityReference

namespace DynApproxIdx.Main.MajorityReferencePermutation
open ErrataDivergence (Word)
open MajorityReference (choose heavy)

def Spec : Prop :=
  ∀ (xs ys : List Word),xs.Perm ys → choose xs=choose ys ∧ heavy xs=heavy ys
end DynApproxIdx.Main.MajorityReferencePermutation


