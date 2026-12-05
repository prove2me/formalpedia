-- Prove2me | solution 1 for GlobalTheory.GaussWidths.all_widths
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:27:44.613655+00:00
-- url     : https://prove2.me/submissions/bdcc4143-e722-4809-b699-56b908889a0e

import Mathlib
import Definitions.hex_50.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzGaussWidth
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfClosedSubmoduleGaussianConvolutionStatement
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAllGaussianWidthsOfFourierStableSchwartz
import Theorems.hex_43.hex_40.Thm_GlobalTheory_GaussWidths_all_widths_of_conv
import Theorems.hex_62.hex_bf.Thm_GlobalTheory_T_mem_of_closedSubmodule_gaussian_convolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FourierTransform MeasureTheory Filter Topology
theorem solution : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Submodule ℂ (SchwartzMap E ℂ)), IsClosed (M : Set (SchwartzMap E ℂ)) →
    (∀ (ℓ : E →L[ℝ] ℝ) (f f₁ : SchwartzMap E ℂ), f ∈ M → (∀ x, f₁ x = (ℓ x : ℂ) * f x) → f₁ ∈ M) →
    (∀ f ∈ M, 𝓕 f ∈ M) →
    ∀ G : SchwartzMap E ℂ, (∀ y, G y = Complex.exp (-((Real.pi * ‖y‖ ^ 2 : ℝ) : ℂ))) → G ∈ M →
    ∀ (c : ℝ), 0 < c → ∀ g : SchwartzMap E ℂ, (∀ y, g y = Complex.exp (-((c * ‖y‖ ^ 2 : ℝ) : ℂ))) → g ∈ M := by
  exact GlobalTheory.GaussWidths.all_widths_of_conv GlobalTheory.T.mem_of_closedSubmodule_gaussian_convolution
