-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RInvL.lintegral_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:53.074286+00:00
-- url     : https://prove2.me/submissions/334876a2-8c1e-4c6f-b356-00f42f7103e3

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_19.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariant
import Theorems.hex_b6.hex_e1.Thm_GlobalTheory_CompanionTheory_IwaHaar_continuous_unipotentGL2
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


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
theorem _root_.solution (ψ : AddChar F Circle) {c : ENNReal}
    (hc : ∀ f : GL (Fin 2) F → ENNReal, Measurable f →
      ∫⁻ p, ∫⁻ x, ENNReal.ofReal (wR p) * f (uni2 x * hI p) ∂selfDualMeasure ψ ∂mIw ψ =
        c * ∫⁻ g, f g ∂LFS.hG ψ)
    {f φ : GL (Fin 2) F → ENNReal} (hf : Measurable f) (hN : ∀ x h, f (uni2 x * h) = f h)
    (hφ : Measurable φ) (h1 : ∀ h, ∫⁻ x, φ (uni2 x * h) ∂selfDualMeasure ψ = 1) :
    ∫⁻ p, ENNReal.ofReal (wR p) * f (hI p) ∂mIw ψ = c * ∫⁻ g, f g * φ g ∂LFS.hG ψ := by
  rw [← hc (fun g => f g * φ g) (hf.mul hφ)]
  refine lintegral_congr fun p => ?_
  have e : ∀ x, ENNReal.ofReal (wR p) * (f (uni2 x * hI p) * φ (uni2 x * hI p)) =
      (ENNReal.ofReal (wR p) * f (hI p)) * φ (uni2 x * hI p) := by
    intro x
    rw [hN, mul_assoc]
  simp_rw [e]
  have hm : Measurable fun x : F => φ (uni2 x * hI p) :=
    hφ.comp (GlobalTheory.CompanionTheory.IwaHaar.continuous_unipotentGL2.mul continuous_const).measurable
  rw [lintegral_const_mul _ hm, h1, mul_one]
end GlobalTheory.CompanionTheory.RInvL
