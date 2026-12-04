-- Prove2me | Definitions.hex_ef.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityIntegralStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityIntegralStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:58:25.987434+00:00
-- url     : https://prove2.me/theorems/efd1fa78-21b8-5ac7-bc53-96b6aaf145f3
-- title:
--   Density Integral Statement
-- statement:
--   Definitions and structural lemmas for Density Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityIntegralStatement.lean

import Mathlib
import Definitions.hex_13.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityIntegral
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


