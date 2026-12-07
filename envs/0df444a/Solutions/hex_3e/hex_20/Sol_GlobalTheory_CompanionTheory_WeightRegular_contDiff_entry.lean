-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeightRegular.contDiff_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:17:59.66276+00:00
-- url     : https://prove2.me/submissions/ca6fe2a8-2ab5-4747-ab48-c5aad541e7e2

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightRegularity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeightRegular
namespace GlobalTheory.CompanionTheory.WeightRegular
theorem _root_.solution (i j : Fin 2) : ContDiff ℝ ⊤ (fun h : M22 => h i j) :=
  (contDiff_apply_apply ℝ ℝ i j)
end GlobalTheory.CompanionTheory.WeightRegular
