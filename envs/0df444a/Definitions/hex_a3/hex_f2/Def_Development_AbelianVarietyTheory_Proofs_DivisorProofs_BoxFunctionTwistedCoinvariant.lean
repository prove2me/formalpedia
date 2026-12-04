-- Prove2me | Definitions.hex_a3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFunctionTwistedCoinvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFunctionTwistedCoinvariant
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T18:49:10.326195+00:00
-- url     : https://prove2.me/theorems/a3f2a8e5-1e8e-5273-b648-48ec5c825cd2
-- title:
--   Box Function Twisted Coinvariant
-- statement:
--   Definitions and structural lemmas for Box Function Twisted Coinvariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxFunctionTwistedCoinvariant.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_61.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFunctionDiagonalActionStatement
import Definitions.hex_18.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFunctionActionBoundedMatrixStatement
import Definitions.hex_5e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBoxBoundedValuationStatement
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model GlobalTheory.RankCoinv


