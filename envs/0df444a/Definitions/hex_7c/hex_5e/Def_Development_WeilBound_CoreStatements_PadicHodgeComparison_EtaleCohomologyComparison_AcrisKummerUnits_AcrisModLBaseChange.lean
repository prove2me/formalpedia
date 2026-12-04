-- Prove2me | Definitions.hex_7c.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_AcrisModLBaseChange
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_AcrisModLBaseChange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:02:27.590003+00:00
-- url     : https://prove2.me/theorems/7c5e74fc-7a04-5cf0-828b-25e0127ab12f
-- title:
--   Acris Mod LBase Change
-- statement:
--   Definitions and structural lemmas for Acris Mod LBase Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/AcrisModLBaseChange.lean

import Mathlib
import Definitions.hex_cf.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingFactsStatement
import Definitions.hex_bc.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisLevelOneFactsStatement
import Definitions.hex_2d.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisLevelSequenceFactsStatement
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg


