-- Prove2me | Definitions.hex_a5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFibreMeasureLocalStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFibreMeasureLocalStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:01:51.200228+00:00
-- url     : https://prove2.me/theorems/a5a2dde6-71c2-57ff-bc6b-4315baf52db0
-- title:
--   Gram Fibre Measure Local Statement
-- statement:
--   Definitions and structural lemmas for Gram Fibre Measure Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GramFibreMeasureLocalStatement.lean

import Mathlib
import Definitions.hex_35.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFibreMeasureLocal
import Mathlib
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Definitions.hex_d7.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalHHermScal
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


