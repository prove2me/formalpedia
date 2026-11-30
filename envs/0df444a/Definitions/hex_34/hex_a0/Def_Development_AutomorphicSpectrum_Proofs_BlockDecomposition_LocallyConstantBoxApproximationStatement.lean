-- Prove2me | Definitions.hex_34.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximationStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T00:02:38.96913+00:00
-- url     : https://prove2.me/theorems/34a0d92b-eda0-50af-b588-18d925047fde
-- title:
--   Locally Constant Box Approximation Statement
-- statement:
--   Definitions and structural lemmas for Locally Constant Box Approximation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocallyConstantBoxApproximationStatement.lean

import Mathlib
import Definitions.hex_05.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximation
import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_ca.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureLocalBallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.Equi
open scoped Classical


