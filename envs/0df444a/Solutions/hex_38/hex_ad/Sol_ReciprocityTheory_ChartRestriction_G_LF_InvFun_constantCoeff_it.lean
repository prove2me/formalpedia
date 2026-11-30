-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.constantCoeff_it
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:06:05.618169+00:00
-- url     : https://prove2.me/submissions/da6a9a92-3038-42fc-aec3-f1bfb00d09dd

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
import Theorems.hex_19.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_constantCoeff_lin
import Theorems.hex_57.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_constantCoeff_nl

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
variable [Fintype σ] [DecidableEq σ] (φ : σ → MvPowerSeries σ R) (L M : Matrix σ σ R)
  (hnl : ∀ i, 2 ≤ (nl φ L i).order)
include hnl
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
theorem _root_.solution (n : ℕ) (i : σ) : constantCoeff (it φ L M n i) = 0 := by
  induction n generalizing i with
  | zero => simp [it]
  | succ n ih =>
    have hs : HasSubst (it φ L M n) := hasSubst_of_constantCoeff_zero ih
    rw [it]
    refine constantCoeff_lin _ _ (fun j => ?_) i
    rw [map_sub, constantCoeff_X, constantCoeff_subst_eq_zero hs ih (constantCoeff_nl φ L hnl j), sub_zero]
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
