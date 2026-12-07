-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GamEquiv.gam_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:47:29.717608+00:00
-- url     : https://prove2.me/submissions/f5354f47-7efe-4720-a1dd-1360093f9bef

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Theorems.hex_a5.hex_cd.Thm_GlobalTheory_CompanionTheory_GamEquiv_localLFactor_comp
import Theorems.hex_32.hex_e2.Thm_GlobalTheory_CompanionTheory_GamEquiv_localEpsilon_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel Topology NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GamEquiv
variable {F F' : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
namespace GlobalTheory.CompanionTheory.GamEquiv
theorem _root_.solution : ∀ (F F' : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F'] [MeasurableSpace F'] [BorelSpace F'] (φ : F ≃+* F'), Continuous φ → Continuous φ.symm → ∀ ψ : AddChar F' Circle, Continuous ψ → ψ ≠ 1 → ∀ μ : F'ˣ →* ℂˣ, IsUnit1 μ → ∀ s : ℂ, gam (ψ.compAddMonoidHom (φ : F →+ F')) (μ.comp (Units.map (φ : F →* F'))) s = gam ψ μ s := by
  intro F F' _ _ _ _ _ _ _ _ _ _ _ _ φ h1 h2 ψ _ _ μ _ s
  have hinv : (μ.comp (Units.map (φ : F →* F')))⁻¹ = (μ⁻¹).comp (Units.map (φ : F →* F')) := rfl
  unfold gam
  rw [hinv, localLFactor_comp φ h1 h2, localLFactor_comp φ h1 h2, localEpsilon_comp φ h1 h2]
end GlobalTheory.CompanionTheory.GamEquiv
