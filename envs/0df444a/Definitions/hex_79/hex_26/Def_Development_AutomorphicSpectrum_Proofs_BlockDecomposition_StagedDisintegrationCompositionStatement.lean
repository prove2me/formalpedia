-- Prove2me | Definitions.hex_79.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedDisintegrationCompositionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedDisintegrationCompositionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:32:06.459597+00:00
-- url     : https://prove2.me/theorems/79268b65-96f2-5807-a4c0-040915aa49d5
-- title:
--   Staged Disintegration Composition Statement
-- statement:
--   Definitions and structural lemmas for Staged Disintegration Composition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StagedDisintegrationCompositionStatement.lean

import Mathlib
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedDisintegrationComposition
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_74.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationParameterContinuousStatement
import Definitions.hex_35.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DisintegrationDensityExists
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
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


