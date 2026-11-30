-- Prove2me | solution 1 for GlobalTheory.T.unipotent_hecke_fourth_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:12.456539+00:00
-- url     : https://prove2.me/submissions/cd955f4f-4057-468c-bbb1-eef97135a159

import Mathlib
import Definitions.hex_e7.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeFourthProperty
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_01.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeFourthPropertyStatement
import Theorems.hex_62.hex_ab.Thm_GlobalTheory_CompanionTheory_TfLoc_transport_open_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.D0a → PositivityTheory.Rg.Tf.Loc.T0 → PositivityTheory.Rg.Tf.Loc.A1 → PositivityTheory.Rg.Tf.Loc.MeasureTransportOpenSet := by
  first | exact @GlobalTheory.CompanionTheory.TfLoc.transport_open_trace | exact GlobalTheory.CompanionTheory.TfLoc.transport_open_trace | (intros; apply GlobalTheory.CompanionTheory.TfLoc.transport_open_trace <;> assumption)
end _root_.GlobalTheory.T
