-- Prove2me | solution 1 for GlobalTheory.T.theta_correspondence_fock_ds_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:02:56.373444+00:00
-- url     : https://prove2.me/submissions/0df8d2dc-48e7-4b16-b8b6-d3d634fcf3cb

import Mathlib
import Definitions.hex_91.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceFockDsUniqueness
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_48.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceFockDsUniquenessStatement
import Theorems.hex_e8.hex_94.Thm_GlobalTheory_ThetaUnique_theta_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ X : ProvA, admH1 X → admH2 X → DiscreteSeriesBlattner X → admQ5 X → admQ7 → admQ8 → ArchimedeanRallisFirst X → ArchimedeanRallisSecond X → ArchimedeanRallisUpDownLine X := by
  first | exact @GlobalTheory.ThetaUnique.theta_unique | exact GlobalTheory.ThetaUnique.theta_unique | (intros; apply GlobalTheory.ThetaUnique.theta_unique <;> assumption)
end _root_.GlobalTheory.T
