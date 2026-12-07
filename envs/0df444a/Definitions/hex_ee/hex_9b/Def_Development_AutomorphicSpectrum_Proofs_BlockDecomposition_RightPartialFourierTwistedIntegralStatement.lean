-- Prove2me | Definitions.hex_ee.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierTwistedIntegralStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierTwistedIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:00:52.105483+00:00
-- url     : https://prove2.me/theorems/ee9b1bdf-0b69-53bc-9fdd-207fcbf2bd25
-- title:
--   Right Partial Fourier Twisted Integral Statement
-- statement:
--   Definitions and structural lemmas for Right Partial Fourier Twisted Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierTwistedIntegralStatement.lean

import Mathlib
import Definitions.hex_cf.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierTwistedIntegral
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel


