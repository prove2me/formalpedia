-- Prove2me | solution 1 for QseriesFormalization.Ch10.four_mul_abs_normForm_le_five_mul_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:09:35.768175+00:00
-- url     : https://prove2.me/submissions/10bdc039-b23f-4064-854b-38fc4f30b939

import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {x y m : Int} (hx : |x| ≤ m) (hy : |y| ≤ m) :
    4 * |x ^ 2 + x * y - y ^ 2| ≤ 5 * m ^ 2 := by
  have hm : 0 ≤ m := le_trans (abs_nonneg x) hx
  have hx_prod : 0 ≤ (m - |x|) * (m + |x|) :=
    mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hm (abs_nonneg x))
  have hy_prod : 0 ≤ (m - |y|) * (m + |y|) :=
    mul_nonneg (sub_nonneg.mpr hy) (add_nonneg hm (abs_nonneg y))
  have hx_sq : x ^ 2 ≤ m ^ 2 := by
    nlinarith [sq_abs x]
  have hy_sq : y ^ 2 ≤ m ^ 2 := by
    nlinarith [sq_abs y]
  have hu : 4 * (x ^ 2 + x * y - y ^ 2) ≤ 5 * m ^ 2 := by
    have hs : 0 ≤ (x - 2 * y) ^ 2 := sq_nonneg (x - 2 * y)
    nlinarith
  have hl : -(5 * m ^ 2) ≤ 4 * (x ^ 2 + x * y - y ^ 2) := by
    have hs : 0 ≤ (2 * x + y) ^ 2 := sq_nonneg (2 * x + y)
    nlinarith
  have habs : |4 * (x ^ 2 + x * y - y ^ 2)| ≤ 5 * m ^ 2 :=
    (abs_le.mpr ⟨hl, hu⟩)
  calc
    4 * |x ^ 2 + x * y - y ^ 2| =
        |4 * (x ^ 2 + x * y - y ^ 2)| := by norm_num [abs_mul]
    _ ≤ 5 * m ^ 2 := habs
end QseriesFormalization.Ch10
