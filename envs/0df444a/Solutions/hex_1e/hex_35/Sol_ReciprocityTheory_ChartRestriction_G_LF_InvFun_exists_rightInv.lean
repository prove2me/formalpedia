-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.exists_rightInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:15:34.605057+00:00
-- url     : https://prove2.me/submissions/7f2b0d18-b5ed-412e-ba51-384997d391f2

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
import Theorems.hex_55.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_two_le_order_nl
import Theorems.hex_5b.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_constantCoeff_lim
import Theorems.hex_9c.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_subst_lim
import Theorems.hex_76.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_coeff_lim_single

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
theorem _root_.solution (φ : σ → MvPowerSeries σ R) (h0 : ∀ i, constantCoeff (φ i) = 0) (L : Matrix σ σ R)
    (h1 : ∀ i j, coeff (Finsupp.single j 1) (φ i) = L i j) (hu : IsUnit L.det) :
    ∃ ψ : σ → MvPowerSeries σ R, (∀ i, constantCoeff (ψ i) = 0) ∧
      (∀ i j, coeff (Finsupp.single j 1) (ψ i) = L⁻¹ i j) ∧ ∀ i, subst ψ (φ i) = X i := by
  have hnl := two_le_order_nl φ L h0 h1
  exact ⟨lim φ L L⁻¹, constantCoeff_lim φ L L⁻¹ hnl, coeff_lim_single φ L L⁻¹ hnl,
    subst_lim φ L L⁻¹ hnl (Matrix.mul_nonsing_inv L hu)⟩
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
