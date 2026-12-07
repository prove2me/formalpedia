-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.continuous_Gf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:04:58.22586+00:00
-- url     : https://prove2.me/submissions/01186a7d-8152-4cc4-85bc-3def7840a542

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
import Theorems.hex_4a.hex_42.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_continuous_mp
import Theorems.hex_a4.hex_fe.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_continuous_diagGL2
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
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ENNReal ComplexConjugate
open Ad3
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
theorem _root_.solution {W W' : GL (Fin 2) F → ℂ} (hW : IsLocallyConstant W)
    (hW' : IsLocallyConstant W') {c : Fˣ →* ℂˣ} (hc : Continuous c) (κ : GL (Fin 2) F) :
    Continuous (Gf W W' c κ) :=
  (((hW.continuous.comp (continuous_diagGL2 κ)).mul
    (Complex.continuous_conj.comp (hW'.continuous.comp (continuous_diagGL2 κ)))).mul
    (Units.continuous_val.comp hc)).mul (continuous_mp _)
end GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
