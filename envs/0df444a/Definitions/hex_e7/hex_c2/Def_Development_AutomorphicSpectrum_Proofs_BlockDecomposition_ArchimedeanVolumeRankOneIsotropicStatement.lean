-- Prove2me | Definitions.hex_e7.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanVolumeRankOneIsotropicStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanVolumeRankOneIsotropicStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:02:56.342951+00:00
-- url     : https://prove2.me/theorems/e7c2d6ea-beb3-5e2a-a879-45e52e6cf11f
-- title:
--   Archimedean Volume Rank One Isotropic Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Volume Rank One Isotropic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanVolumeRankOneIsotropicStatement.lean

import Mathlib
import Definitions.hex_ea.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanVolumeRankOneIsotropic
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free


