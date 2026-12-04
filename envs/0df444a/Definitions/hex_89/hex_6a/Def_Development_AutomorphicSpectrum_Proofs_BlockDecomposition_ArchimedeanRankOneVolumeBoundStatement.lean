-- Prove2me | Definitions.hex_89.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRankOneVolumeBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRankOneVolumeBoundStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:54:58.994919+00:00
-- url     : https://prove2.me/theorems/896ae6b8-432b-5fb4-8ed8-b4e261094b09
-- title:
--   Archimedean Rank One Volume Bound Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Rank One Volume Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanRankOneVolumeBoundStatement.lean

import Mathlib
import Definitions.hex_02.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRankOneVolumeBound
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_3c.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoreR
import Definitions.hex_43.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussQ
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Inf0 GlobalTheory.CompanionTheory.SW.BB


