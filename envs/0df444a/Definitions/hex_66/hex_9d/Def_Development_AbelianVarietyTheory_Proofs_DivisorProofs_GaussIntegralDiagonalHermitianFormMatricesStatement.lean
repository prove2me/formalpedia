-- Prove2me | Definitions.hex_66.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralDiagonalHermitianFormMatricesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralDiagonalHermitianFormMatricesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:17.741771+00:00
-- url     : https://prove2.me/theorems/669def18-2c4d-5431-b9d6-1fa239fe8f47
-- title:
--   Gauss Integral Diagonal Hermitian Form Matrices Statement
-- statement:
--   Definitions and structural lemmas for Gauss Integral Diagonal Hermitian Form Matrices Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussIntegralDiagonalHermitianFormMatricesStatement.lean

import Mathlib
import Definitions.hex_f3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralDiagonalHermitianFormMatrices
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


