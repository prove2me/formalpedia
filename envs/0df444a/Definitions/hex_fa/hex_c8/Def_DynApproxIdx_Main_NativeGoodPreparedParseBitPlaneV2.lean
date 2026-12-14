-- Prove2me | Definitions.hex_fa.hex_c8.Def_DynApproxIdx_Main_NativeGoodPreparedParseBitPlaneV2
-- name    : DynApproxIdx_Main_NativeGoodPreparedParseBitPlaneV2
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T02:22:02.945795+00:00
-- url     : https://prove2.me/theorems/fac8d7df-c132-558c-ab87-b0029ecc738b
-- title:
--   Prepared sampled flags form the parse bitplane
-- statement:
--   Suppose a sampled partition has written one Boolean flag at its side-plane address for every prepared identifier. If every replacement row refers to a prepared identifier and the word width is positive, the resulting memory satisfies the parse compiler’s bitplane condition for those rows. This connects the sampled side data to the physical compiler input.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; sampled partition-plane preparation and native parse compiler input

import Definitions.hex_86.hex_c3.Def_DynApproxIdx_Main_NativePreparePartitionPlane
import Definitions.hex_c7.hex_98.Def_DynApproxIdx_Main_NativeReplacementTree

namespace DynApproxIdx.Main.NativeGoodPreparedParseBitPlaneV2
open NativeSubstringPassInput NativeReplacementTree NativePreparePartitionPlane
open TemporarySideJournal NativeLazyParseSide DynBrooks

/-- A sampled partition writes each prepared identifier's Boolean flag at its side-plane
address. If compiler-row identifiers are covered by those writes and the word width is
positive, the resulting memory satisfies the parse compiler's bitplane condition. -/
def Spec : Prop :=
  ∀ {w : ℕ} (g : Plan) (bitBase : ℕ) (rs : List NativeReplacementTree.Row)
    (side : ℕ → Bool) (d : Config w),
    0 < w →
    bitBase = g.sideBase →
    (∀ r ∈ rs, ∃ b ∈ g.items, b.1 = r.2) →
    (∀ b ∈ g.items, d.mem (g.sideBase+b.1) = NativeLazyParseSide.word (side b.1)) →
    NativeReplacementTree.bitPlane bitBase side (TemporarySideJournal.observe d).mem rs

end DynApproxIdx.Main.NativeGoodPreparedParseBitPlaneV2


