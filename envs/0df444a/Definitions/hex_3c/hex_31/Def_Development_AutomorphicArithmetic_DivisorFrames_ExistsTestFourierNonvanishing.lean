-- Prove2me | Definitions.hex_3c.hex_31.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsTestFourierNonvanishing
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsTestFourierNonvanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:22:47.899984+00:00
-- url     : https://prove2.me/theorems/3c31ba17-e116-424f-a307-2cf580c3aa8f
-- title:
--   Exists Test Fourier Nonvanishing
-- statement:
--   Definitions and structural lemmas for Exists Test Fourier Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsTestFourierNonvanishing.lean

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_d1.hex_f2.Def_Development_AutomorphicArithmetic_DivisorFrames_GaussianFourierConjPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
noncomputable def gk (k : ℕ) (s : ℂ) : ℂ :=
  (starRingEnd ℂ s) ^ k * Complex.exp (-(Real.pi : ℂ) * (‖s‖ : ℂ) ^ 2)


