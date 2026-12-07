-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJHaar.measurable_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:00:20.099925+00:00
-- url     : https://prove2.me/submissions/3932acfa-7709-4025-b126-3f5def74cd59

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Theorems.hex_d1.hex_79.Thm_GlobalTheory_CompanionTheory_GJHaar_rho_eq
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_7f.hex_aa.Thm_GroundTheory_LocalField_continuous_modulus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJHaar
theorem _root_.solution : Measurable (rho : GL (Fin 2) F → ℝ≥0∞) := by
  have h : Continuous fun g : GL (Fin 2) F => modulus (g : Matrix (Fin 2) (Fin 2) F).det :=
    continuous_modulus.comp (Continuous.matrix_det Units.continuous_val)
  have h2 : Measurable fun g : GL (Fin 2) F => modulus (g : Matrix (Fin 2) (Fin 2) F).det :=
    h.measurable
  have : (rho : GL (Fin 2) F → ℝ≥0∞) = fun g : GL (Fin 2) F =>
      (((modulus (g : Matrix (Fin 2) (Fin 2) F).det ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) := funext rho_eq
  rw [this]
  exact ((h2.pow_const 2).inv).coe_nnreal_ennreal
end GlobalTheory.CompanionTheory.GJHaar
