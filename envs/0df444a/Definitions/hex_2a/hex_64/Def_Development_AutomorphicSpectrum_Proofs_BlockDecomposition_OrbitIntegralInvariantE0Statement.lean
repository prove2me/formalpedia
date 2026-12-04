-- Prove2me | Definitions.hex_2a.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitIntegralInvariantE0Statement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitIntegralInvariantE0Statement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:24:02.909169+00:00
-- url     : https://prove2.me/theorems/2a64fd52-0d3c-5f3a-8c44-737eb0edc183
-- title:
--   Orbit Integral Invariant E0 Statement
-- statement:
--   Definitions and structural lemmas for Orbit Integral Invariant E0 Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitIntegralInvariantE0Statement.lean

import Mathlib
import Definitions.hex_2b.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitIntegralInvariantE0
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage


