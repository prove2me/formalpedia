-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains.mem_admissibleImaginary_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:48.148308+00:00
-- url     : https://prove2.me/submissions/dd3b8daa-7a61-4081-8f57-5ee56a08142a

import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_73.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FractionalSliceDomains
import Theorems.hex_b9.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_FD_AdmissibleHermitianColumns_flow_mem_dom_iff
import Theorems.hex_4e.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_emb
import Theorems.hex_02.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_FD_emb_ne_zero
import Theorems.hex_64.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_FD_flowDomainCriterion_holds
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_emb
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
theorem _root_.solution (hx : x ∈ X.dom) (hξ : X.IsIso ξ) (y : X.Ψ → ℝ) :
    y ∈ AdmissibleHermitianColumns.admissibleImaginary X ξ x ↔ ∀ τ, 0 < 1 + X.c τ * y τ * X.maj x τ (Data.emb τ.1 ξ) := by
  have he : X.IsIsoV (fun τ => Data.emb τ.1 ξ) := fun τ =>
    ⟨by rw [ReciprocityTheory.ChartRestriction.G.FD.hermC_emb, hξ.2.1, map_zero], ReciprocityTheory.ChartRestriction.G.FD.emb_ne_zero τ.1 hξ.2.2⟩
  have h1 := AdmissibleHermitianColumns.flow_mem_dom_iff (X := X) hξ.2.1 x hx (fun τ => (y τ : ℂ) * I)
  have h1' : X.flow ξ (fun τ => (y τ : ℂ) * I) x ∈ X.dom ↔ y ∈ AdmissibleHermitianColumns.admissibleImaginary X ξ x := by
    rw [h1]
    apply iff_of_eq
    congr 1
    funext τ
    simp
  have h2 := ((flowDomainCriterion_holds (E := E)) r X (fun τ => Data.emb τ.1 ξ) he x hx
    (fun τ => (y τ : ℂ) * I)).1
  have hfl : X.flow ξ (fun τ => (y τ : ℂ) * I) x =
      X.flowV (fun τ => Data.emb τ.1 ξ) (fun τ => (y τ : ℂ) * I) x := rfl
  rw [← h1', hfl, h2]
  refine forall_congr' fun τ => ?_
  simp only [Data.ttV, Complex.mul_I_im, Complex.ofReal_re]
  rw [div_div_eq_mul_div, div_one]
  have e : y τ * (X.c τ * X.maj x τ (Data.emb τ.1 ξ)) = X.c τ * y τ * X.maj x τ (Data.emb τ.1 ξ) := by
    ring
  rw [e]
end ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
