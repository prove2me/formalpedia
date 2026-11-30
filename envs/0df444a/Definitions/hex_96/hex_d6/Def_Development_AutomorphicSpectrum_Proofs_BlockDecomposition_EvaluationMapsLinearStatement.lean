-- Prove2me | Definitions.hex_96.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:45:25.881966+00:00
-- url     : https://prove2.me/theorems/96d6fc0b-3232-5f17-a744-e65525ee497f
-- title:
--   Evaluation Maps Linear Statement
-- statement:
--   Definitions and structural lemmas for Evaluation Maps Linear Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationMapsLinearStatement.lean

import Mathlib
import Definitions.hex_4f.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinear
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct


