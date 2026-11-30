-- Prove2me | Definitions.hex_aa.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityTimeDerivativeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityTimeDerivativeStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:05:16.798571+00:00
-- url     : https://prove2.me/theorems/aa8af0c0-373c-5282-9c71-4eed1433e3fe
-- title:
--   Energy Density Time Derivative Statement
-- statement:
--   Definitions and structural lemmas for Energy Density Time Derivative Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyDensityTimeDerivativeStatement.lean

import Mathlib
import Definitions.hex_c7.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityTimeDerivative
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


