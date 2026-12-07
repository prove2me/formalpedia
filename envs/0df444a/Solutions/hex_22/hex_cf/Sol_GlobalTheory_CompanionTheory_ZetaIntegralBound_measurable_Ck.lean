-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZetaIntegralBound.measurable_Ck
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:02:51.529532+00:00
-- url     : https://prove2.me/submissions/0676c030-abd6-429a-b83a-f33cc9e1e624

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_be.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariantStatement
import Definitions.hex_cb.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFiniteStatement
import Definitions.hex_61.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedModulusPowerFiniteStatement
import Definitions.hex_34.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTranslateEntriesBounded
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaMajorantFinite
import Theorems.hex_24.hex_7e.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_cont_mx
import Theorems.hex_32.hex_24.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_cont_det
import Theorems.hex_5a.hex_56.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_isClosed_ball2
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZetaIntegralBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.ZetaIntegralBound
theorem _root_.solution (R ε : ℝ) :
    Measurable fun q : GL (Fin 2) F × GL (Fin 2) F => Ck R ε q.1 q.2 := by
  haveI : SecondCountableTopology (GL (Fin 2) F) := GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
  have e : (fun q : GL (Fin 2) F × GL (Fin 2) F => Ck R ε q.1 q.2) =
      Set.indicator (Prod.fst ⁻¹' ball2 R) (fun q => ENNReal.ofReal
        (((modulus (q.1.val).det : ℝ) / mx (e2r (q.2 * q.1)) ^ 2) ^ (1 / 2 - ε))) := by
    funext q
    rfl
  rw [e]
  have h1 : Continuous fun q : GL (Fin 2) F × GL (Fin 2) F => (modulus (q.1.val).det : ℝ) :=
    cont_det.comp continuous_fst
  have h2 : Continuous fun q : GL (Fin 2) F × GL (Fin 2) F => mx (e2r (q.2 * q.1)) :=
    cont_mx.comp (continuous_snd.mul continuous_fst)
  exact Measurable.indicator (ENNReal.measurable_ofReal.comp
    ((h1.measurable.div (h2.measurable.pow_const 2)).pow_const _))
    (measurable_fst (isClosed_ball2 R).measurableSet)
end GlobalTheory.CompanionTheory.ZetaIntegralBound
