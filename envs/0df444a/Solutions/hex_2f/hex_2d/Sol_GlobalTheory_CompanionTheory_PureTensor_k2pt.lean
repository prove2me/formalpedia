-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PureTensor.k2pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:18:35.69733+00:00
-- url     : https://prove2.me/submissions/5450e97d-9a90-4d94-a058-e42c4b1196ae

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Theorems.hex_0a.hex_ff.Thm_GlobalTheory_CompanionTheory_PureTensor_schwartzBruhat_pure_tensor_sum
import Theorems.hex_e2.hex_b6.Thm_GroundTheory_Automorphic_GodementSectionLocal_mem_schwartzBruhat2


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTensor
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.PureTensor
theorem _root_.solution : Ad3.K.GL2LocalData.SchwartzBruhatProductDecomposition := by
  intro F _ _ _ _ _ _ ψ _ Φ hΦ
  obtain ⟨n, f, g, hf, hg, hfg⟩ := schwartzBruhat_pure_tensor_sum Φ hΦ.1 hΦ.2
  exact ⟨n, f, g, hf, fun i => GodementSectionLocal.mem_schwartzBruhat2.2 (hg i), hfg⟩
end GlobalTheory.CompanionTheory.PureTensor
