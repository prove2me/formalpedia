-- Prove2me | Definitions.hex_4f.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValuePermInvariantStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValuePermInvariantStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T13:23:21.037527+00:00
-- url     : https://prove2.me/theorems/4f373d41-2264-5e27-8677-5eb1a83703fe
-- title:
--   Gelfand Value Perm Invariant Statement
-- statement:
--   Definitions and structural lemmas for Gelfand Value Perm Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandValuePermInvariantStatement.lean

import Mathlib
import Definitions.hex_a7.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValuePermInvariant
import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


