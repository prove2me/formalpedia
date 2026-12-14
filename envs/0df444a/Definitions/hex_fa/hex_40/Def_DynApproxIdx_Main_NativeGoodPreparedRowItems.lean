-- Prove2me | Definitions.hex_fa.hex_40.Def_DynApproxIdx_Main_NativeGoodPreparedRowItems
-- name    : DynApproxIdx_Main_NativeGoodPreparedRowItems
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T02:41:45.669238+00:00
-- url     : https://prove2.me/theorems/fa40222e-8cd0-5e7d-afb3-4fd597444b5b
-- title:
--   Partition item coverage for concrete replacement rows
-- statement:
--   Given a concrete list of replacement rows, one can form a substring partition plan whose unit items contain every row identifier. This gives an explicit plan-level source for the row-ID coverage condition used by the parse compiler’s bitplane adapter.
-- source:
--   Native substring partition plan and native replacement-row representation in the formalization of Dynamic Approximate Text Indexing.

import Definitions.hex_a8.hex_6f.Def_DynApproxIdx_Main_NativeSubstringPassInput
import Definitions.hex_c7.hex_98.Def_DynApproxIdx_Main_NativeReplacementTree

namespace DynApproxIdx.Main.NativeGoodPreparedRowItems
open NativeSubstringPassInput NativeReplacementTree

/-- A partition plan can list every compiler-row identifier as a unit item. -/
def fromRows (radix widthBase sideBase leftBase rightBase dst : ℕ)
    (rs : List NativeReplacementTree.Row) : Plan :=
  { radix := radix
    widthBase := widthBase
    sideBase := sideBase
    leftBase := leftBase
    rightBase := rightBase
    dst := dst
    leftIds := rs.map Prod.snd
    rightIds := []
    leftEnd := none
    rightEnd := none }

/-- Every replacement-row identifier is covered by the constructed partition plan. -/
def Spec : Prop :=
  ∀ (radix widthBase sideBase leftBase rightBase dst : ℕ)
    (rs : List NativeReplacementTree.Row) (r : NativeReplacementTree.Row),
    r ∈ rs →
    ∃ b ∈ (fromRows radix widthBase sideBase leftBase rightBase dst rs).items,
      b.1 = r.2

end DynApproxIdx.Main.NativeGoodPreparedRowItems


