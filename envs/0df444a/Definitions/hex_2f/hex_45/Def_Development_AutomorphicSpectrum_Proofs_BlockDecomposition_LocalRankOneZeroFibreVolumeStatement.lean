-- Prove2me | Definitions.hex_2f.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneZeroFibreVolumeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneZeroFibreVolumeStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:24:18.246852+00:00
-- url     : https://prove2.me/theorems/2f458e75-2647-50cd-8c71-da092cc96192
-- title:
--   Local Rank One Zero Fibre Volume Statement
-- statement:
--   Definitions and structural lemmas for Local Rank One Zero Fibre Volume Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalRankOneZeroFibreVolumeStatement.lean

import Mathlib
import Definitions.hex_2c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneZeroFibreVolume
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass


