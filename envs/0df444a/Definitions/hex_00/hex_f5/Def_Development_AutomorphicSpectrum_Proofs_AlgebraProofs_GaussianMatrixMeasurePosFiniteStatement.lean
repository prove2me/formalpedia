-- Prove2me | Definitions.hex_00.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFiniteStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFiniteStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T13:16:20.648713+00:00
-- url     : https://prove2.me/theorems/00f54cc9-b5b6-56f0-8a3b-304ccde5eda5
-- title:
--   Gaussian Matrix Measure Pos Finite Statement
-- statement:
--   Definitions and structural lemmas for Gaussian Matrix Measure Pos Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GaussianMatrixMeasurePosFiniteStatement.lean

import Mathlib
import Definitions.hex_f6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFinite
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


