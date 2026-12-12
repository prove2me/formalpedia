-- Prove2me | Definitions.hex_31.hex_01.Def_DynApproxIdx_Main_NativeGoodEmptyContextEdges
-- name    : DynApproxIdx_Main_NativeGoodEmptyContextEdges
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T15:04:27.602849+00:00
-- url     : https://prove2.me/theorems/3101fd51-01fa-5a79-b07c-98520d12d650
-- title:
--   The empty parse row has empty dual-fringe contexts
-- statement:
--   At the initial empty parse row, both endpoint contexts for a dual-fringe patch are empty. Consequently the edge-cell conditions for the old and new windows hold without assumptions on the width plane or side plane.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes
import Definitions.hex_29.hex_c7.Def_DynApproxIdx_Main_NativeEditFringes

namespace DynApproxIdx.Main.NativeGoodEmptyContextEdges
open NativeEditFringes MeasuredParseEndpoints NativeRunBoundaries DualPatchFringes
open FixedScaleController OrderedNameTable
open RangeTree.RAM

/-- On the initial empty parse row, both fringe contexts are empty. Therefore the dual-fringe
edge-cell obligations hold without any width- or side-plane assumptions. -/
def Spec : Prop :=
  ∀ (R wb sb bo bn mo mn : ℕ) (dec : ℕ → ParseSymbol)
    (name : ParseSymbol → ℕ) (op : FragmentPass) (s : NatState)
    (w : ℕ → ℕ) (side : ℕ → Bool),
    let x : OrderedNameTable.Table := none
    let xs := NativeEditFringes.sequence dec (DualPatchFringes.form x)
    let l := NativeEditFringes.left op name (xs.take 0)
    let r := NativeEditFringes.right op name (xs.drop 0)
    edgeCells R wb sb bo mo w side s l r ∧
    edgeCells R wb sb bn mn w side s l r

end DynApproxIdx.Main.NativeGoodEmptyContextEdges


