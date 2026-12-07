-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphericalVector.unr_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:01.472485+00:00
-- url     : https://prove2.me/submissions/8f5f033c-c904-4231-9da8-19aa23d059d5

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_2a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOneUnramified
import Theorems.hex_43.hex_46.Thm_GroundTheory_LocalField_ord_units_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 Ad3.R
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphericalVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SphericalVector
theorem _root_.solution {μ : Fˣ →* ℂˣ} (u : IsUnramifiedChar μ) {ϖ : Fˣ} (h : ord (ϖ : F) = 1) :
    μ ϖ = μ (unifUnit F) := by
  have hm : ϖ * (unifUnit F)⁻¹ ∈ unitFiltrationUnits F 0 := by
    rw [mem_unitFiltrationUnits_zero_iff_ord, ord_units_mul, ord_units_inv, ord_unifUnit, h]
    omega
  have h1 : μ (ϖ * (unifUnit F)⁻¹) = 1 := u hm
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  exact h1
end GlobalTheory.CompanionTheory.SphericalVector
