-- Prove2me | Definitions.hex_7c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNorm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNorm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:13:38.885486+00:00
-- url     : https://prove2.me/theorems/7c2a244a-8f96-53f4-984c-c8daa35dd61f
-- title:
--   Twisted Finiteness Separable Norm
-- statement:
--   Definitions and structural lemmas for Twisted Finiteness Separable Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedFinitenessSeparableNorm.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_0d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigKQMemIntKQ
import Definitions.hex_b5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFr
import Definitions.hex_de.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerNormInvariantStatement
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecompositionStatement
import Definitions.hex_73.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormFixedDecompositionStatement
import Definitions.hex_4c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCentralizerCommutativeStatement
import Definitions.hex_ce.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFinitelyGeneratedModOpenStatement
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
namespace GlobalTheory.TwFinGL
end GlobalTheory.TwFinGL


