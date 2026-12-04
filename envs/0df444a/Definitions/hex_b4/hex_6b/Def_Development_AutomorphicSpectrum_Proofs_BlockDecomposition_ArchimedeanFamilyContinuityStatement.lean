-- Prove2me | Definitions.hex_b4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanFamilyContinuityStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanFamilyContinuityStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:09:56.409846+00:00
-- url     : https://prove2.me/theorems/b46bcd5c-3115-5201-9d4c-97a52547aa0b
-- title:
--   Archimedean Family Continuity Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Family Continuity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanFamilyContinuityStatement.lean

import Mathlib
import Definitions.hex_ec.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanFamilyContinuity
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


