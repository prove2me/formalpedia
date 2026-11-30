-- Prove2me | Definitions.hex_5c.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBinaryGramDensityStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBinaryGramDensityStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:30:25.492778+00:00
-- url     : https://prove2.me/theorems/5cce5efa-f174-422d-a6b1-fdde661a48ce
-- title:
--   Local Binary Gram Density Statement
-- statement:
--   Definitions and structural lemmas for Local Binary Gram Density Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalBinaryGramDensityStatement.lean

import Mathlib
import Definitions.hex_cd.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalBinaryGramDensity
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Mass
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal


