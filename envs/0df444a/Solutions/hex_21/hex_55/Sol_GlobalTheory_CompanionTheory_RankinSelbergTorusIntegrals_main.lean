-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:27.681404+00:00
-- url     : https://prove2.me/submissions/8c0473bd-0fa6-4b98-89c9-04e4bf1b7fde

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
import Theorems.hex_59.hex_90.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
namespace GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
theorem _root_.solution : Ad3.R.A2 → Ad3.R.A4 → Ad3.R.A3 := by
  intro h2 h4 F _ _ _ _ _ _ ψ hψ
  obtain ⟨C₀, hC₀, h1, h2'⟩ := h2 F ψ hψ
  exact ⟨C₀ ^ 3, pow_ne_zero _ hC₀, fun μ₁ μ₂ c hμ₁ hμ₂ hc φ₁ φ₃ hφ₁ hφ₃ s hs =>
    GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.key hψ h1 h2' h4 hμ₁ hμ₂ hc hφ₁ hφ₃ hs⟩
end GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
