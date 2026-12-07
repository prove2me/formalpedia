-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.stronglyMeasurable_whittakerGL2_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:32.212069+00:00
-- url     : https://prove2.me/submissions/7537754d-efb5-42ba-a65f-568444e0a060

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Theorems.hex_96.hex_1c.Thm_GlobalTheory_CompanionTheory_GodementFE_measurable_ph
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_diag_mul
import Theorems.hex_fe.hex_6e.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_godement
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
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
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (k : ℕ) (f : SchwartzMap (Fin 2 → ℂ) ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    StronglyMeasurable fun a : ℂ => W2 k f (d2 a * g) := by
  have hF : StronglyMeasurable fun q : ℂ × ℂ =>
      ∫ y : ℂ, f (Matrix.vecMul ![q.2, q.2 * y] (d2 q.1 * g)) * psiC (-y) :=
    (continuous_godement f g).stronglyMeasurable.integral_prod_right'
  have hT : StronglyMeasurable fun q : ℂ × ℂ => ph (4 * (k : ℤ) - 4) q.2 :=
    ((measurable_ph _).comp measurable_snd).stronglyMeasurable
  have hH : StronglyMeasurable fun a : ℂ => ∫ t : ℂ, ph (4 * (k : ℤ) - 4) t *
      ∫ y : ℂ, f (Matrix.vecMul ![t, t * y] (d2 a * g)) * psiC (-y) :=
    (hT.mul hF).integral_prod_right'
  have hdet : Continuous fun a : ℂ => (d2 a * g).det := (continuous_diag_mul g).matrix_det
  have hP : StronglyMeasurable fun a : ℂ => ph (2 * (k : ℤ) - 2) (d2 a * g).det :=
    ((measurable_ph _).comp hdet.measurable).stronglyMeasurable
  have hN : StronglyMeasurable fun a : ℂ => (((‖(d2 a * g).det‖ : ℝ)) : ℂ) :=
    (Complex.continuous_ofReal.comp hdet.norm).stronglyMeasurable
  exact (hP.mul hN).mul hH
end GlobalTheory.CompanionTheory.GodementFE
