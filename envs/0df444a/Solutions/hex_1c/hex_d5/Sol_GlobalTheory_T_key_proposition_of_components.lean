-- Prove2me | solution 1 for GlobalTheory.T.key_proposition_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:45:55.471962+00:00
-- url     : https://prove2.me/submissions/7524f773-fc15-43b0-9e00-a65e6ef6df36

import Mathlib
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponentsStatement
import Theorems.hex_30.hex_22.Thm_GlobalTheory_CompanionTheory_KeyAsm_key_of_steps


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
theorem _root_.solution : PositivityTheory.RgDs.K.LowAlg → PositivityTheory.RgDs.K.HolFacts → PositivityTheory.RgDs.K.EquivSection → PositivityTheory.RgDs.K.RhoRep → PositivityTheory.RgDs.K.ActEquiv → PositivityTheory.RgDs.K.RhoTorus → PositivityTheory.RgDs.K.TorW → PositivityTheory.RgDs.K.Transfer → PositivityTheory.RgDs.K.Exhaust → PositivityTheory.RgDs.K.BetaWeight → PositivityTheory.RgDs.Key := by
  first | exact @GlobalTheory.CompanionTheory.KeyAsm.key_of_steps | exact GlobalTheory.CompanionTheory.KeyAsm.key_of_steps | (intros; apply GlobalTheory.CompanionTheory.KeyAsm.key_of_steps <;> assumption)
end _root_.GlobalTheory.T
