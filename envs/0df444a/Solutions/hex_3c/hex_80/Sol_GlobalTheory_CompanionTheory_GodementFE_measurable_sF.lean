-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.measurable_sF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:24:55.395783+00:00
-- url     : https://prove2.me/submissions/10a7c6ca-c6b8-463f-9bd5-c9db52e9ed83

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Theorems.hex_32.hex_c6.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_psiC
import Theorems.hex_14.hex_f2.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_vec
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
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
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (f : SchwartzMap (Fin 2 → ℂ) ℂ) :
    Measurable fun p : ℂ × ℂ => sF f p.1 p.2 := by
  have hc : Continuous fun q : (ℂ × ℂ) × ℂ => f ![q.1.1, q.2] * psiC (-(q.2 * q.1.2)) := by
    have h1 : Continuous fun q : (ℂ × ℂ) × ℂ => psiC (-(q.2 * q.1.2)) := by
      have : Continuous fun q : (ℂ × ℂ) × ℂ => -(q.2 * q.1.2) := by fun_prop
      exact continuous_psiC.comp this
    have h2 : Continuous fun q : (ℂ × ℂ) × ℂ => (q.1.1, q.2) := by fun_prop
    exact (f.continuous.comp (continuous_vec.comp h2)).mul h1
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
end GlobalTheory.CompanionTheory.GodementFE
