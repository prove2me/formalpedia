-- Prove2me | solution 1 for CVQKD.SecondSimplification.densityIntegral_positive_map
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:29.247891+00:00
-- url     : https://prove2.me/submissions/4121b8b4-f745-4d3c-903f-54b171a89f75

import Definitions.hex_44.hex_29.Def_CVQKD_SecondSimplification_TraceNormCompleteness
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section

/-! Ordinary Bochner integration in the completed, genuine Hermitian trace
norm. The existing total positive integral is identified only on its proved
integrable positive domain; its exceptional-input convention is unchanged. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]

theorem solution
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [SeparableSpace G]
    (L : HermitianTC H →L[ℝ] HermitianTC G)
    (hL : ∀ T, Positive T → Positive (L T))
    {f : X → HermitianTC H} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    densityIntegral (fun x => L (f x)) μ = L (densityIntegral f μ) := by
  rw [densityIntegral_eq_bochner (L.integrable_comp hf) (hp.mono fun x hx => hL _ hx),
    densityIntegral_eq_bochner hf hp]
  exact L.integral_comp_comm hf
