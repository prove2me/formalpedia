-- Prove2me | Definitions.hex_d9.hex_97.Def_DynApproxIdx_Main_NativeGoodPreparedRowBitPlane
-- name    : DynApproxIdx_Main_NativeGoodPreparedRowBitPlane
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T02:51:33.608805+00:00
-- url     : https://prove2.me/theorems/d997a76a-29f4-5c26-9327-f15512437925
-- title:
--   Replacement rows inherit the prepared sampled bitplane
-- statement:
--   For positive word width, form the substring partition plan with one unit item for every replacement-row identifier. If the prepared memory stores the scheduled side bit for each plan item at the side-plane address, then the observed memory satisfies the parse compiler’s bitplane condition on the replacement rows.
-- source:
--   Native substring partition-plane preparation and native replacement-row representation in the formalization of Dynamic Approximate Text Indexing.

import Definitions.hex_fa.hex_40.Def_DynApproxIdx_Main_NativeGoodPreparedRowItems
import Definitions.hex_fa.hex_c8.Def_DynApproxIdx_Main_NativeGoodPreparedParseBitPlaneV2

namespace DynApproxIdx.Main.NativeGoodPreparedRowBitPlane
open NativeGoodPreparedRowItems NativeGoodPreparedParseBitPlaneV2
open NativeSubstringPassInput NativeReplacementTree
open TemporarySideJournal NativeLazyParseSide DynBrooks

/-- When the partition plan is built from the replacement rows, its sampled side-plane output
directly supplies the compiler bitplane for those rows. -/
def Spec : Prop :=
  ∀ {w : ℕ} (radix widthBase bitBase leftBase rightBase dst : ℕ)
    (rs : List NativeReplacementTree.Row) (side : ℕ → Bool) (d : Config w),
    0 < w →
    bitBase = (fromRows radix widthBase bitBase leftBase rightBase dst rs).sideBase →
    (∀ b ∈ (fromRows radix widthBase bitBase leftBase rightBase dst rs).items,
      d.mem (bitBase+b.1) = NativeLazyParseSide.word (side b.1)) →
    NativeReplacementTree.bitPlane bitBase side (TemporarySideJournal.observe d).mem rs

end DynApproxIdx.Main.NativeGoodPreparedRowBitPlane


