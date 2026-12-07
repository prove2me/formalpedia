-- Prove2me | Definitions.hex_39.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemRangeNormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemRangeNormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:51:49.949514+00:00
-- url     : https://prove2.me/theorems/39aa229f-933b-5c9f-9ffb-f077647a06a8
-- title:
--   Mul Mem Range Norm Statement
-- statement:
--   Definitions and structural lemmas for Mul Mem Range Norm Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulMemRangeNormStatement.lean

import Mathlib
import Definitions.hex_41.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemRangeNorm
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)


