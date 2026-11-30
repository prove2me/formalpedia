-- Prove2me | Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTailStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTailStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:32:05.84761+00:00
-- url     : https://prove2.me/theorems/daaeebc2-e772-4cfb-9dde-620aabb0f785
-- title:
--   Der Tail Statement
-- statement:
--   Definitions and structural lemmas for Der Tail Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerTailStatement.lean

import Mathlib
import Definitions.hex_d8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTail
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical


