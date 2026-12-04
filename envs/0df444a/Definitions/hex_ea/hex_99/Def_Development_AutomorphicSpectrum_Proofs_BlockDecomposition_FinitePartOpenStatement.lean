-- Prove2me | Definitions.hex_ea.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePartOpenStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePartOpenStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:11:41.020534+00:00
-- url     : https://prove2.me/theorems/ea99e2af-daa5-5791-95fc-3846cf4ee606
-- title:
--   Finite Part Open Statement
-- statement:
--   Definitions and structural lemmas for Finite Part Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinitePartOpenStatement.lean

import Mathlib
import Definitions.hex_08.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePartOpen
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


