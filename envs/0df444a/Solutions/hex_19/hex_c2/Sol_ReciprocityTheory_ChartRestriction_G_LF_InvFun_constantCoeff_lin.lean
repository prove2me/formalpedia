-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.constantCoeff_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:55:07.974791+00:00
-- url     : https://prove2.me/submissions/4ac49e99-f2e7-4cf3-addd-d2f31b2581e5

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
theorem _root_.solution (A : Matrix σ σ R) (f : σ → MvPowerSeries σ R) (h : ∀ j, constantCoeff (f j) = 0)
    (i : σ) : constantCoeff (lin A f i) = 0 := by
  simp [lin, h]
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
