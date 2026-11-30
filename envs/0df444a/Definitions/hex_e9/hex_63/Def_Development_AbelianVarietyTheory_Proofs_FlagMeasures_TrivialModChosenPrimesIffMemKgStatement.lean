-- Prove2me | Definitions.hex_e9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialModChosenPrimesIffMemKgStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialModChosenPrimesIffMemKgStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:49:51.809503+00:00
-- url     : https://prove2.me/theorems/e9635ff4-8a1e-59e9-9b6f-1c022b97044d
-- title:
--   Trivial Mod Chosen Primes Iff Mem Kg Statement
-- statement:
--   Definitions and structural lemmas for Trivial Mod Chosen Primes Iff Mem Kg Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialModChosenPrimesIffMemKgStatement.lean

import Mathlib
import Definitions.hex_61.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialModChosenPrimesIffMemKg
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical


