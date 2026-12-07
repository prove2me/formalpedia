-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJHaar.measurable_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:34:17.426439+00:00
-- url     : https://prove2.me/submissions/cd8ee8a3-18b8-466d-944e-a4f6970dda30

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne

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
theorem _root_.solution : Measurable fun p : (Fin 2 → F) × F × F => ent p.1 p.2.1 p.2.2 := by
  refine measurable_pi_iff.2 fun ij => ?_
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j
  · exact measurable_snd.snd
  · exact measurable_snd.fst
  · exact (measurable_pi_apply 0).comp measurable_fst
  · exact (measurable_pi_apply 1).comp measurable_fst
end GlobalTheory.CompanionTheory.GJHaar
