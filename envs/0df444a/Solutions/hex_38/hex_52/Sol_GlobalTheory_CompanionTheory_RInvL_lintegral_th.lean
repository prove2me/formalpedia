-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RInvL.lintegral_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:40:34.041551+00:00
-- url     : https://prove2.me/submissions/389d73dc-df80-41c8-90e5-629d5a1db0fd

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_19.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariant
import Theorems.hex_06.hex_de.Thm_GlobalTheory_CompanionTheory_RInvL_ratio_left_unipotent_add
import Theorems.hex_b4.hex_a3.Thm_GlobalTheory_CompanionTheory_RInvL_measurableSet_integers
import Theorems.hex_dd.hex_06.Thm_GroundTheory_LocalField_selfDualMeasure_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RInvL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RInvL
theorem _root_.solution (ψ : AddChar F Circle) (h : GL (Fin 2) F) :
    ∫⁻ x, th ψ (uni2 x * h) ∂selfDualMeasure ψ = 1 := by
  have hO : selfDualMeasure ψ (𝒪[F] : Set F) ≠ 0 := by
    rw [selfDualMeasure_integers]
    exact ENNReal.coe_ne_zero.2 (selfDualMeasure_coeff_ne_zero ψ)
  have hT : selfDualMeasure ψ (𝒪[F] : Set F) ≠ ⊤ := by
    rw [selfDualMeasure_integers]
    exact ENNReal.coe_ne_top
  have hm : Measurable ((𝒪[F] : Set F).indicator (1 : F → ENNReal)) :=
    measurable_one.indicator measurableSet_integers
  have e : ∀ x : F, th ψ (uni2 x * h) =
      (selfDualMeasure ψ (𝒪[F] : Set F))⁻¹ * (𝒪[F] : Set F).indicator 1 (rat h + x) := by
    intro x
    rw [th, ratio_left_unipotent_add]
  simp_rw [e]
  have hm' : Measurable fun x : F => (𝒪[F] : Set F).indicator (1 : F → ENNReal) (rat h + x) :=
    hm.comp (measurable_const_add _)
  rw [lintegral_const_mul _ hm',
    lintegral_add_left_eq_self ((𝒪[F] : Set F).indicator (1 : F → ENNReal)) (rat h),
    lintegral_indicator_one measurableSet_integers]
  exact ENNReal.inv_mul_cancel hO hT
end GlobalTheory.CompanionTheory.RInvL
