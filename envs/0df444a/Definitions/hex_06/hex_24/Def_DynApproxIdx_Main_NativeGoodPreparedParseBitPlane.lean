-- Prove2me | Definitions.hex_06.hex_24.Def_DynApproxIdx_Main_NativeGoodPreparedParseBitPlane
-- name    : DynApproxIdx_Main_NativeGoodPreparedParseBitPlane
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T02:18:34.100482+00:00
-- url     : https://prove2.me/theorems/06244f53-cab8-5e5e-aeeb-c01648e0839c
-- title:
--   Prepared sampled flags form the parse bitplane
-- statement:
--   Suppose a sampled partition has written one Boolean flag at its side-plane address for every prepared identifier. If every replacement row refers to a prepared identifier, the resulting memory satisfies the parse compiler’s bitplane condition for those rows. This connects the sampled side data to the physical compiler input.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; sampled partition-plane preparation and native parse compiler input

import Definitions.hex_86.hex_c3.Def_DynApproxIdx_Main_NativePreparePartitionPlane
import Definitions.hex_c7.hex_98.Def_DynApproxIdx_Main_NativeReplacementTree

namespace DynApproxIdx.Main.NativeGoodPreparedParseBitPlane
open NativeSubstringPassInput NativeReplacementTree NativePreparePartitionPlane
open TemporarySideJournal NativeLazyParseSide DynBrooks

/-- The sampled partition writes one flag per prepared identifier. If every compiler row
uses one of those identifiers, the resulting memory is the bit plane needed by parse replay. -/
def Spec : Prop :=
  ∀ {w : ℕ} (g : Plan) (bitBase : ℕ) (rs : List NativeReplacementTree.Row)
    (d : Config w),
    bitBase = g.sideBase →
    (∀ r ∈ rs, ∃ b ∈ g.items, b.1 = r.2) →
    (∀ b ∈ g.items, ∃ flag, d.mem (g.sideBase+b.1) = NativeLazyParseSide.word flag) →
    ∃ side : ℕ → Bool,
      NativeReplacementTree.bitPlane bitBase side (TemporarySideJournal.observe d).mem rs

end DynApproxIdx.Main.NativeGoodPreparedParseBitPlane


