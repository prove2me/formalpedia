-- Prove2me | solution 1 for GlobalTheory.T.whittaker_right_translation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:23:50.530032+00:00
-- url     : https://prove2.me/submissions/f7b4bc65-bcde-46ad-b079-6f08fb990117

import Mathlib
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslationStatement
import Theorems.hex_34.hex_20.Thm_GlobalTheory_CompanionTheory_WhittakerTrans_sTrans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.SchwartzSpaceL2.STrans := by
  first | exact @GlobalTheory.CompanionTheory.WhittakerTrans.sTrans | exact GlobalTheory.CompanionTheory.WhittakerTrans.sTrans | (intros; apply GlobalTheory.CompanionTheory.WhittakerTrans.sTrans <;> assumption)
end _root_.GlobalTheory.T
