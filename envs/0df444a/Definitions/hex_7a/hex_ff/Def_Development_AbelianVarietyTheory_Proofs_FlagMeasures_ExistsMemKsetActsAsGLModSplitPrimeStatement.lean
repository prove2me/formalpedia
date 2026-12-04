-- Prove2me | Definitions.hex_7a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemKsetActsAsGLModSplitPrimeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemKsetActsAsGLModSplitPrimeStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:40:00.922174+00:00
-- url     : https://prove2.me/theorems/7affc1bf-95f8-500f-ae61-697b8495161b
-- title:
--   Exists Mem Kset Acts As GLMod Split Prime Statement
-- statement:
--   Definitions and structural lemmas for Exists Mem Kset Acts As GLMod Split Prime Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMemKsetActsAsGLModSplitPrimeStatement.lean

import Mathlib
import Definitions.hex_da.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemKsetActsAsGLModSplitPrime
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


