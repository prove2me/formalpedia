-- Prove2me | Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusUnitaryCharUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusUnitaryCharUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:06:54.324367+00:00
-- url     : https://prove2.me/theorems/0693063e-0ef7-5ec0-bd3f-f58471f766ca
-- title:
--   Frobenius Unitary Char Unique
-- statement:
--   Definitions and structural lemmas for Frobenius Unitary Char Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusUnitaryCharUnique.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_08.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemSpan
import Definitions.hex_53.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusReciprocityUnitaryStatement
import Definitions.hex_2c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonrealCharFunctionalUniqueStatement
import Definitions.hex_a9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishOfMultInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip
open scoped Matrix


