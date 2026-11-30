-- Prove2me | Definitions.hex_5e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingFacts
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingFacts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:46:09.124543+00:00
-- url     : https://prove2.me/theorems/5e646d3f-e0cd-58c3-a228-b9b3d7c790f9
-- title:
--   Integral Ring Facts
-- statement:
--   Definitions and structural lemmas for Integral Ring Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRingFacts.lean

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
namespace GlobalTheory.CompanionTheory.TiltFacts
variable (l : ℕ) [Fact l.Prime]
end GlobalTheory.CompanionTheory.TiltFacts


