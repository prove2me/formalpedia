-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaHaar.lintegral_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:57.853737+00:00
-- url     : https://prove2.me/submissions/ec0bb67c-05bd-4a3d-bf2a-23a9fad25261

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaHaar
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.CompanionTheory.IwaHaar
theorem _root_.solution (K : Subgroup G) (ρ : Measure G) [SFinite ρ] (hρK : ∀ᵐ k ∂ρ, k ∈ K)
    (μ : Measure G) [SFinite μ] (hμ : ∀ k ∈ K, μ.map (· * k) = μ)
    {f : G → ENNReal} (hf : Measurable f) :
    ∫⁻ g, ∫⁻ k, f (g * k) ∂ρ ∂μ = ρ Set.univ * ∫⁻ g, f g ∂μ := by
  have hm : Measurable (Function.uncurry fun g k : G => f (g * k)) := hf.comp measurable_mul
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 : ∀ᵐ k ∂ρ, ∫⁻ g, f (g * k) ∂μ = ∫⁻ g, f g ∂μ := by
    filter_upwards [hρK] with k hk
    conv_rhs => rw [← hμ k hk]
    rw [lintegral_map hf (measurable_mul_const k)]
  rw [lintegral_congr_ae h1, lintegral_const, mul_comm]
end GlobalTheory.CompanionTheory.IwaHaar
