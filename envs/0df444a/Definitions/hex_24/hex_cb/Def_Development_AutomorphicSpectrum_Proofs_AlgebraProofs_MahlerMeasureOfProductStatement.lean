-- Prove2me | Definitions.hex_24.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMeasureOfProductStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMeasureOfProductStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T13:14:23.500577+00:00
-- url     : https://prove2.me/theorems/24cb922b-c020-5107-bb3c-03825bb169ac
-- title:
--   Mahler Measure Of Product Statement
-- statement:
--   Definitions and structural lemmas for Mahler Measure Of Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MahlerMeasureOfProductStatement.lean

import Mathlib
import Definitions.hex_5b.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerMeasureOfProduct
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal


