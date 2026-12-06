-- Prove2me | Definitions.hex_cd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecomposition
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:11.490475+00:00
-- url     : https://prove2.me/theorems/cd5d9f01-866f-5bcb-adf8-28b380257503
-- title:
--   Twisted Centralizer Decomposition
-- statement:
--   Definitions and structural lemmas for Twisted Centralizer Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerDecomposition.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessGl1UnramifiedStatement
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
namespace GlobalTheory.TwFin
end GlobalTheory.TwFin


