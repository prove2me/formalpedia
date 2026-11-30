-- Prove2me | Definitions.hex_f5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFourSqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFourSqStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-24T21:48:54.235822+00:00
-- url     : https://prove2.me/theorems/f5d3cbcd-f729-4c7d-bbbb-594f855e1a85
-- title:
--   Lintegral Four Sq Statement
-- statement:
--   Definitions and structural lemmas for Lintegral Four Sq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralFourSqStatement.lean

import Mathlib
import Definitions.hex_07.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFourSq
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


