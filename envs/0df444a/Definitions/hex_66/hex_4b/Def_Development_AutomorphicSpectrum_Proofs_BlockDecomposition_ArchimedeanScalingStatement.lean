-- Prove2me | Definitions.hex_66.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanScalingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanScalingStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:11:40.975735+00:00
-- url     : https://prove2.me/theorems/664b4735-94a2-5d2f-8b0e-788d24c7f437
-- title:
--   Archimedean Scaling Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Scaling Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanScalingStatement.lean

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanScaling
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


