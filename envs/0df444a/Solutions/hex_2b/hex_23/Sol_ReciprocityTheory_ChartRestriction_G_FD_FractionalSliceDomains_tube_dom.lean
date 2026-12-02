-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains.tube_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:52.815931+00:00
-- url     : https://prove2.me/submissions/b4c566c5-6a87-42f5-8598-eaa97da0db23

import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_73.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FractionalSliceDomains
import Theorems.hex_b9.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_FD_AdmissibleHermitianColumns_flow_mem_dom_iff
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex MajorantConjugateTransfer TwoSidedBoostBounds
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
variable {r : ℕ} (X : Data E r)
variable {ξ : Fin r → E} {x : Frame X.Ψ r} {n : ℕ} (ω : Module.Basis (Fin n) ℝ (X.Ψ → ℝ))
namespace ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
theorem _root_.solution (hx : x ∈ X.dom) (hξ : X.IsIso ξ) {u : Fin n → ℂ}
    (hu : u ∈ ReciprocityTheory.L2DbarEstimates.Y.tube n (Om X ξ x ω)) :
    X.flow ξ (fun τ => ∑ j, u j * (ω j τ : ℂ)) x ∈ X.dom := by
  refine (AdmissibleHermitianColumns.flow_mem_dom_iff (X := X) hξ.2.1 x hx (fun τ => ∑ j, u j * (ω j τ : ℂ))).2 ?_
  have e : (fun τ => (∑ j, u j * (ω j τ : ℂ)).im) = fun τ => ∑ j, (u j).im * ω j τ := by
    funext τ
    simp [Complex.im_sum, Complex.mul_im]
  rw [e]
  exact hu
end ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
