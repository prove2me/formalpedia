-- Prove2me | Definitions.hex_ba.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGaussIntegralHermitianQuadraticCharacterStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGaussIntegralHermitianQuadraticCharacterStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:30:11.181419+00:00
-- url     : https://prove2.me/theorems/bac91ed4-286b-5e87-b1f5-d1b01f1b7109
-- title:
--   Has Gauss Integral Hermitian Quadratic Character Statement
-- statement:
--   Definitions and structural lemmas for Has Gauss Integral Hermitian Quadratic Character Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGaussIntegralHermitianQuadraticCharacterStatement.lean

import Mathlib
import Definitions.hex_d9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGaussIntegralHermitianQuadraticCharacter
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


