-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:13:33.969076+00:00
-- url     : https://prove2.me/submissions/85935368-778a-41b8-89d9-b0b60509462d

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_01.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationFourthHypothesis
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_7e.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualChangeOfVariablesIdentities
import Theorems.hex_8f.hex_64.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_h_mul_inv
import Theorems.hex_b9.hex_41.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_second_vector_long_weyl_transpose_inv
import Theorems.hex_92.hex_ed.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_dual_whittaker_long_weyl_transpose_inv
import Theorems.hex_80.hex_61.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_mp_of_val_neg
import Theorems.hex_c3.hex_7d.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_det_g
import Theorems.hex_74.hex_2c.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_mp_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar
theorem _root_.solution (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (W₀ : GL (Fin 2) F → ℂ) (h z : GL (Fin 2) F) (s : ℂ) :
    e2r (h * (tinv z⁻¹ * w2 * h)⁻¹) = (z⁻¹ : GL (Fin 2) F).val *ᵥ e1 ∧
    dW2 W₀ (h * (tinv z⁻¹ * w2 * h)⁻¹) = W₀ z ∧
    mp (GeneralLinearGroup.det (tinv z⁻¹ * w2 * h)) s =
      mp (GeneralLinearGroup.det z) s * mp (GeneralLinearGroup.det h) s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h_mul_inv, second_vector_long_weyl_transpose_inv]
  · rw [h_mul_inv, dual_whittaker_long_weyl_transpose_inv]
  · rw [det_g, mp_of_val_neg, GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup.mp_mul]
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar
