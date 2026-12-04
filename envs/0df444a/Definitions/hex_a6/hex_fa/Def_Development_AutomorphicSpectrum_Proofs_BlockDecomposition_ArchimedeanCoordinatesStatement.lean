-- Prove2me | Definitions.hex_a6.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCoordinatesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:10:47.066981+00:00
-- url     : https://prove2.me/theorems/a6fa3520-2eba-5905-b3bc-1035036b8f25
-- title:
--   Archimedean Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanCoordinatesStatement.lean

import Mathlib
import Definitions.hex_c2.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCoordinates
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix


