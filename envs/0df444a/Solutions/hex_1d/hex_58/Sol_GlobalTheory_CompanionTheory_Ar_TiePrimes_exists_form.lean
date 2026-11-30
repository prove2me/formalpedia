-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePrimes.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:28.613589+00:00
-- url     : https://prove2.me/submissions/1cdd8023-6c29-4be9-aae1-c018c45272f5

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Theorems.hex_9f.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_mul
import Theorems.hex_f7.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_add
import Theorems.hex_f1.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_C
import Theorems.hex_a0.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_X
import Theorems.hex_87.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_cMon

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.TiePrimes
theorem _root_.solution (c : ∀ k, J k) (f : MRing J) :
    ∃ (D : K → ℕ) (F : MRing J), IsMultiHomog F D ∧
      ∀ (R : Type) [CommRing R] (r : (Σ k, J k) → R), (∀ k, r ⟨k, c k⟩ = 1) → aeval r F = aeval r f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, homog_C a, fun _ _ _ _ => rfl⟩
  | add f g hf hg =>
    obtain ⟨D₁, F₁, h₁, e₁⟩ := hf
    obtain ⟨D₂, F₂, h₂, e₂⟩ := hg
    refine ⟨D₁ + D₂, F₁ * cMon c D₂ + F₂ * cMon c D₁, homog_add (homog_mul h₁ (homog_cMon c D₂)) ?_, ?_⟩
    · have := homog_mul h₂ (homog_cMon c D₁)
      rwa [add_comm] at this
    · intro R _ r hr
      have hm : ∀ D, aeval r (cMon c D) = 1 := fun D => by
        simp [cMon, hr]
      simp [hm, e₁ R r hr, e₂ R r hr]
  | mul_X f p hf =>
    obtain ⟨D, F, h, e⟩ := hf
    exact ⟨D + Pi.single p.1 1, F * X p, homog_mul h (homog_X p), fun R _ r hr => by simp [e R r hr]⟩
end GlobalTheory.CompanionTheory.Ar.TiePrimes
