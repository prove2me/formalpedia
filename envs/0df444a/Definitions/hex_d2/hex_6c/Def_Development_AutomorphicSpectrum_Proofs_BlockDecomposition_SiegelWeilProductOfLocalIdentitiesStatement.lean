-- Prove2me | Definitions.hex_d2.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilProductOfLocalIdentitiesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilProductOfLocalIdentitiesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:57:38.71949+00:00
-- url     : https://prove2.me/theorems/d26c0275-98d9-593b-a08c-8c1eae4c6fac
-- title:
--   Siegel Weil Product Of Local Identities Statement
-- statement:
--   Definitions and structural lemmas for Siegel Weil Product Of Local Identities Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilProductOfLocalIdentitiesStatement.lean

import Mathlib
import Definitions.hex_57.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilProductOfLocalIdentities
import Definitions.hex_95.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableEmbeddingOfInjectiveProperStatement
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_a6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTamagawaMeasureNormalization
import Definitions.hex_dd.hex_15.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddRankOneBlock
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


