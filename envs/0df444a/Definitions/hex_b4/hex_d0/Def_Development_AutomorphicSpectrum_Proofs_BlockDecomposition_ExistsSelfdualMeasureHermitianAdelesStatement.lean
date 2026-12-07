-- Prove2me | Definitions.hex_b4.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfdualMeasureHermitianAdelesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfdualMeasureHermitianAdelesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:20.537853+00:00
-- url     : https://prove2.me/theorems/b4d0f722-748b-5831-83d1-d417d15de5d7
-- title:
--   Exists Selfdual Measure Hermitian Adeles Statement
-- statement:
--   Definitions and structural lemmas for Exists Selfdual Measure Hermitian Adeles Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSelfdualMeasureHermitianAdelesStatement.lean

import Mathlib
import Definitions.hex_2e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfdualMeasureHermitianAdeles
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_ec.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSelfDualForm
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory
open scoped TensorProduct


