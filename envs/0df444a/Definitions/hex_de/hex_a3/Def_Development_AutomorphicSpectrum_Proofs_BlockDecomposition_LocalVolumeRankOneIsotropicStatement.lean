-- Prove2me | Definitions.hex_de.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeRankOneIsotropicStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeRankOneIsotropicStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:10:01.977487+00:00
-- url     : https://prove2.me/theorems/dea3565f-c432-55fa-9882-b371432dc717
-- title:
--   Local Volume Rank One Isotropic Statement
-- statement:
--   Definitions and structural lemmas for Local Volume Rank One Isotropic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalVolumeRankOneIsotropicStatement.lean

import Mathlib
import Definitions.hex_4d.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeRankOneIsotropic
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


