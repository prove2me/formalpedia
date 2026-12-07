-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Unfolding.cont_Bq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:44:41.318812+00:00
-- url     : https://prove2.me/submissions/27eaa4b1-fc36-453b-8003-46bd7e5aff7e

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_be.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariantStatement
import Definitions.hex_b8.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementVectorDecayBoundStatement
import Definitions.hex_79.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerVectorGaugeBoundStatement
import Definitions.hex_ac.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierContinuousBoundedSupportStatement
import Definitions.hex_3b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OuterZetaIntegrandBoundStatement
import Definitions.hex_bd.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOuterZetaIntegrandStatement
import Definitions.hex_c6.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralEqGroupIntegralStatement
import Definitions.hex_27.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralTranslateInvarianceStatement
import Definitions.hex_66.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaMajorantFiniteStatement
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_51.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaPullback
import Definitions.hex_65.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationFirstHypothesis
import Theorems.hex_45.hex_66.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_cont_mp
import Theorems.hex_e0.hex_ed.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_cont_det
import Theorems.hex_d4.hex_22.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_continuous_second_vector_GL2
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_0a.hex_45.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_AqCont_cont_det
import Theorems.hex_1e.hex_31.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_AqCont_continuous_second_vector_GL2
import Theorems.hex_af.hex_f5.Thm_GlobalTheory_CompanionTheory_PureTensor_LCC_mul
import Theorems.hex_32.hex_24.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_cont_det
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Unfolding
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2Unfolding
theorem _root_.solution (ψ : AddChar F Circle) {W₀ W' : GL (Fin 2) F → ℂ} {Φ : Matrix (Fin 2) (Fin 3) F → ℂ} (s : ℂ)
    (c₀ : Continuous W₀) (c₁ : Continuous W')
    (cP : Continuous (fun q : Matrix (Fin 2) (Fin 2) F × (Fin 2 → F) => pFT ψ Φ q.1 q.2)) (g : GL (Fin 2) F) :
    Continuous (Bq ψ W₀ W' Φ s g) := by
  show Continuous fun h => W₀ h * W' (h * g) * pFT ψ Φ g.val (e2r h) * mp (GeneralLinearGroup.det h) s
  have a1 : Continuous fun h : GL (Fin 2) F => pFT ψ Φ g.val (e2r h) :=
    cP.comp (continuous_const.prodMk continuous_second_vector_GL2)
  exact ((c₀.mul (c₁.comp (continuous_id.mul continuous_const))).mul a1).mul ((cont_mp s).comp cont_det)
end GlobalTheory.CompanionTheory.GL2Unfolding
