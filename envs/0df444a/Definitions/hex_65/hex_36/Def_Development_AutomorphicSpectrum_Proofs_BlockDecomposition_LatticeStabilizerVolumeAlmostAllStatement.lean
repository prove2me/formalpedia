-- Prove2me | Definitions.hex_65.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeStabilizerVolumeAlmostAllStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeStabilizerVolumeAlmostAllStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:03:20.42372+00:00
-- url     : https://prove2.me/theorems/6536e938-3720-561f-85fc-f375a20b91bf
-- title:
--   Lattice Stabilizer Volume Almost All Statement
-- statement:
--   Definitions and structural lemmas for Lattice Stabilizer Volume Almost All Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeStabilizerVolumeAlmostAllStatement.lean

import Mathlib
import Definitions.hex_b1.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeStabilizerVolumeAlmostAll
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep


