-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.lin_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:07:09.615295+00:00
-- url     : https://prove2.me/submissions/d59182e7-0abc-4259-aa26-a632fe67adf6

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
variable [Fintype σ] [DecidableEq σ]
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
theorem _root_.solution (A B : Matrix σ σ R) (f : σ → MvPowerSeries σ R) :
    lin A (lin B f) = lin (A * B) f := by
  funext i
  simp only [lin, Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, ← mul_assoc, ← map_mul]
  exact Finset.sum_comm
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
