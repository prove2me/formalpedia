-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Factorization.RealPlace.cont_rI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:04.991463+00:00
-- url     : https://prove2.me/submissions/1025958f-6f74-4060-a1c1-1d90a070669a

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_5f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealWhittakerStatement
import Definitions.hex_88.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormRealWhittakerTorusLeStatement
import Definitions.hex_a7.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylTransposeInvIwasawaRealStatement
import Definitions.hex_c7.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddingIwasawaRealOrthogonalStatement
import Definitions.hex_d9.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Weyl3TransposeInvEmbeddingIwasawaStatement
import Definitions.hex_26.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfSmoothRealGL3Statement
import Definitions.hex_c0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealEmbeddingGL3Statement
import Definitions.hex_f4.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealTransposeInvStatement
import Definitions.hex_fb.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousIwasawaRealParametrizationStatement
import Definitions.hex_59.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealRotationOrthogonalStatement
import Definitions.hex_7e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaRealOfDecayStatement
import Definitions.hex_9c.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZetaIntegrandDecayBoundStatement
import Definitions.hex_cd.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaIntegralConvergence
import Theorems.hex_dc.hex_73.Thm_GlobalTheory_CompanionTheory_GL2Factorization_RealPlace_cont_chR
import Theorems.hex_a2.hex_a6.Thm_GlobalTheory_T_continuous_iwasawa_real_parametrization
import Theorems.hex_d2.hex_77.Thm_GlobalTheory_T_continuous_real_embedding_GL3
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
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.RealPlace
namespace GlobalTheory.CompanionTheory.GL2Factorization.RealPlace
theorem _root_.solution {W₃ : GL (Fin 3) ℝ → ℂ} {W₂ : GL (Fin 2) ℝ → ℂ} (c3 : Continuous W₃) (c2 : Continuous W₂) (s : ℂ) :
    Continuous (fun p : ℝˣ × ℝˣ × GL (Fin 2) ℝ => rI W₃ W₂ s p.1 p.2.1 p.2.2) := by
  unfold rI
  have h := GlobalTheory.T.continuous_iwasawa_real_parametrization
  have h1 : Continuous (fun p : ℝˣ × ℝˣ × GL (Fin 2) ℝ => p.1) := continuous_fst
  have h2 : Continuous (fun p : ℝˣ × ℝˣ × GL (Fin 2) ℝ => p.2.1) := continuous_snd.fst
  exact (((c3.comp (GlobalTheory.T.continuous_real_embedding_GL3.comp h)).mul (c2.comp h)).mul ((cont_chR _).comp h1)).mul ((cont_chR _).comp h2)
end GlobalTheory.CompanionTheory.GL2Factorization.RealPlace
