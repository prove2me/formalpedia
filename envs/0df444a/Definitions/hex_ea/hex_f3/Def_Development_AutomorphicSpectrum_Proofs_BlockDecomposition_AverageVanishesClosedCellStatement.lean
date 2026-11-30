-- Prove2me | Definitions.hex_ea.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesClosedCellStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesClosedCellStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:29:22.98814+00:00
-- url     : https://prove2.me/theorems/eaf346e2-f57f-594c-b067-8f5f4c3432d7
-- title:
--   Average Vanishes Closed Cell Statement
-- statement:
--   Definitions and structural lemmas for Average Vanishes Closed Cell Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageVanishesClosedCellStatement.lean

import Mathlib
import Definitions.hex_79.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesClosedCell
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


