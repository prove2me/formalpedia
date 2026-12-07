-- Prove2me | solution 1 for GlobalTheory.T.mixed_polarization_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:38.771133+00:00
-- url     : https://prove2.me/submissions/87cc5dca-9c4c-4e61-b8a8-c93ea492acd7

import Mathlib
import Definitions.hex_a0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPolarizationIdentity
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_17.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPolarizationIdentityStatement
import Theorems.hex_cf.hex_bd.Thm_GlobalTheory_CompanionTheory_MixZ_PolarProof_polar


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
theorem _root_.solution : GlobalTheory.CompanionTheory.MixZ.Polar := by
  first | exact @GlobalTheory.CompanionTheory.MixZ.PolarProof.polar | exact GlobalTheory.CompanionTheory.MixZ.PolarProof.polar | (intros; apply GlobalTheory.CompanionTheory.MixZ.PolarProof.polar <;> assumption)
end _root_.GlobalTheory.T
