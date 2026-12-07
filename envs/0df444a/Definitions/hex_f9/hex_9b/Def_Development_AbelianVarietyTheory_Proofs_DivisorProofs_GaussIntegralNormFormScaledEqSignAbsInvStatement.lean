-- Prove2me | Definitions.hex_f9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralNormFormScaledEqSignAbsInvStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralNormFormScaledEqSignAbsInvStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:45.854524+00:00
-- url     : https://prove2.me/theorems/f99bdc5b-d171-5f8f-a073-e110ccf5de92
-- title:
--   Gauss Integral Norm Form Scaled Eq Sign Abs Inv Statement
-- statement:
--   Definitions and structural lemmas for Gauss Integral Norm Form Scaled Eq Sign Abs Inv Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussIntegralNormFormScaledEqSignAbsInvStatement.lean

import Mathlib
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralNormFormScaledEqSignAbsInv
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


