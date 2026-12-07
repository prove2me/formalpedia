-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJTwo.PhkS.continuous_mx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:47:04.571059+00:00
-- url     : https://prove2.me/submissions/2c98914e-b64f-41e1-b336-f27034edaa19

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelBoundedCompactSupport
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
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.PhkS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.GJTwo.PhkS
theorem _root_.solution : Continuous (mx : (Fin 2 → F) → ℝ) := by
  unfold mx
  exact ((NNReal.continuous_coe.comp continuous_modulus).comp (continuous_apply 0)).max
    ((NNReal.continuous_coe.comp continuous_modulus).comp (continuous_apply 1))
end GlobalTheory.CompanionTheory.GJTwo.PhkS
