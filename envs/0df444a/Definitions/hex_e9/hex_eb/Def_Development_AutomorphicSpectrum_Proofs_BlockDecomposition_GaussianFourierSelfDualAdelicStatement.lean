-- Prove2me | Definitions.hex_e9.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianFourierSelfDualAdelicStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianFourierSelfDualAdelicStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T04:26:03.547439+00:00
-- url     : https://prove2.me/theorems/e9eb3032-297b-5000-bab0-856bb863d6b0
-- title:
--   Gaussian Fourier Self Dual Adelic Statement
-- statement:
--   Definitions and structural lemmas for Gaussian Fourier Self Dual Adelic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianFourierSelfDualAdelicStatement.lean

import Mathlib
import Definitions.hex_a9.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianFourierSelfDualAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped ENNReal NNReal


