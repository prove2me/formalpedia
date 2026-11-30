-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.pow_sub_pow_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:01:37.11798+00:00
-- url     : https://prove2.me/submissions/7aa6fb75-6465-44d0-aebb-d78b60c25bf0

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.LF ReciprocityTheory.ChartRestriction.G.LF.InvFun
variable {σ R : Type} [CommRing R]
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
theorem _root_.solution (x y : MvPowerSeries σ R) (k : ℕ∞) (hxy : k ≤ (x - y).order)
    (hx : 1 ≤ x.order) (hy : 1 ≤ y.order) (n : ℕ) :
    k + n ≤ (x ^ n - y ^ n).order + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = (x ^ n - y ^ n) * x + y ^ n * (x - y) := by ring
    have hyn : (n : ℕ∞) ≤ (y ^ n).order := by
      refine le_trans ?_ (le_order_pow (f := y) n)
      simpa using (nsmul_le_nsmul_right hy n)
    have h1 : (x ^ n - y ^ n).order + x.order ≤ ((x ^ n - y ^ n) * x).order := le_order_mul
    have h2 : (y ^ n).order + (x - y).order ≤ (y ^ n * (x - y)).order := le_order_mul
    have hm := min_order_le_add (f := (x ^ n - y ^ n) * x) (g := y ^ n * (x - y))
    rw [e]
    refine le_trans ?_ (add_le_add hm (le_refl (1 : ℕ∞)))
    rw [← min_add_add_right]
    refine le_min ?_ ?_
    · calc k + ((n + 1 : ℕ) : ℕ∞) = (k + n) + 1 := by push_cast; ring
        _ ≤ ((x ^ n - y ^ n).order + 1) + 1 := by gcongr
        _ ≤ ((x ^ n - y ^ n).order + x.order) + 1 := by gcongr
        _ ≤ _ := by gcongr
    · calc k + ((n + 1 : ℕ) : ℕ∞) = ((n : ℕ∞) + k) + 1 := by push_cast; ring
        _ ≤ ((y ^ n).order + (x - y).order) + 1 := by gcongr
        _ ≤ _ := by gcongr
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
