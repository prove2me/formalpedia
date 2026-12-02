-- Prove2me | solution 1 for GlobalTheory.T.integral_unfold_weighted_average
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:06:05.456165+00:00
-- url     : https://prove2.me/submissions/92562497-30f5-4850-9822-30d56cbaf842

import Mathlib
import Definitions.hex_c3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnfoldWeightedAverage
import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_98.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnfoldWeightedAverageStatement
import Theorems.hex_dd.hex_f1.Thm_GlobalTheory_CompanionTheory_LocVan_integral_eq_zero_of_unfolding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G H : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (μ : Measure G) [μ.IsMulLeftInvariant] [SFinite μ] [MeasurableSpace H] (ν : Measure H) [SFinite ν]
  (u : H → G), Measurable u → ∀ (w ρ : G → ℝ≥0∞) (F : G → ℂ), Measurable w → Measurable ρ → Measurable F →
  (∀ g, ∫⁻ h, w ((u h)⁻¹ * g) ∂ν = 1) → (∀ h g, ρ (u h * g) = ρ g) →
  (∀ q, ∫ h, F (u h * q) ∂ν = 0) → ∫ g, F g * ((ρ g).toReal : ℂ) ∂μ = 0 := by
  first | exact @GlobalTheory.CompanionTheory.LocVan.integral_eq_zero_of_unfolding | exact GlobalTheory.CompanionTheory.LocVan.integral_eq_zero_of_unfolding | (intros; apply GlobalTheory.CompanionTheory.LocVan.integral_eq_zero_of_unfolding <;> assumption)
end _root_.GlobalTheory.T
