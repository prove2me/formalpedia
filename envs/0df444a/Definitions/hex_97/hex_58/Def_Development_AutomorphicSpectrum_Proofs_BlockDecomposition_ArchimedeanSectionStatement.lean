-- Prove2me | Definitions.hex_97.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSectionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSectionStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T19:20:45.158316+00:00
-- url     : https://prove2.me/theorems/9758af79-4521-5f10-ba34-6b949e207487
-- title:
--   Archimedean Section Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Section Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanSectionStatement.lean

import Mathlib
import Definitions.hex_20.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSection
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


