-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GG.gelfandGraevMultOne_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:22:51.980782+00:00
-- url     : https://prove2.me/submissions/7c5aaed9-3dd7-4d47-8708-2427393e2fc3

import Mathlib
import Definitions.hex_b2.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicBase
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_3e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_SemilocalMultiplicity_GelfandGraevMultOneHolds
import Theorems.hex_09.hex_ab.Thm_Formalism_L2_SG_Closed_GelfandGraevMultOne_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.GGMirabolic
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GG
namespace GlobalTheory.CompanionTheory.GG
theorem _root_.solution : GelfandGraevMultOne :=
  Formalism.L2.SG.Closed.GelfandGraevMultOne_holds
end GlobalTheory.CompanionTheory.GG
