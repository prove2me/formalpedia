-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DampedWhittakerGauge.modulus_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:39.626375+00:00
-- url     : https://prove2.me/submissions/56e16c04-28f0-4edf-bddf-670bfcf1fa5a

import Mathlib
import Definitions.hex_34.hex_06.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_WhittakerModelGL2
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.modulus_one



set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedWhittakerGauge
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.DampedWhittakerGauge
theorem _root_.solution {k : GL (Fin 2) F} (hk : k ∈ GLnLocal.integralGL F 2) :
    modulus ((GeneralLinearGroup.det k : Fˣ) : F) = 1 := by
  obtain ⟨h1, h2⟩ := (GLnLocal.mem_integralGL_iff F 2).1 hk
  have hO : ∀ g : GL (Fin 2) F, (∀ i j, (g : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]) →
      modulus ((GeneralLinearGroup.det g : Fˣ) : F) ≤ 1 := by
    intro g hg
    rw [modulus_le_one_iff, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    exact sub_mem (mul_mem (hg 0 0) (hg 1 1)) (mul_mem (hg 0 1) (hg 1 0))
  have a1 := hO k h1
  have a2 := hO k⁻¹ h2
  have hm : modulus ((GeneralLinearGroup.det k : Fˣ) : F) *
      modulus ((GeneralLinearGroup.det k⁻¹ : Fˣ) : F) = 1 := by
    rw [← modulus_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      modulus_one]
  refine le_antisymm a1 ?_
  calc (1 : ℝ≥0) = _ := hm.symm
    _ ≤ modulus ((GeneralLinearGroup.det k : Fˣ) : F) * 1 := by gcongr
    _ = _ := mul_one _
end GlobalTheory.CompanionTheory.DampedWhittakerGauge
