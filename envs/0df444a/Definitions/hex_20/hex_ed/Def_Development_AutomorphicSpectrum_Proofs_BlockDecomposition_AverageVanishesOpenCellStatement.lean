-- Prove2me | Definitions.hex_20.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesOpenCellStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesOpenCellStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T07:57:44.42214+00:00
-- url     : https://prove2.me/theorems/20ed2c84-b571-5fb2-8846-1588a4df5acf
-- title:
--   Average Vanishes Open Cell Statement
-- statement:
--   Definitions and structural lemmas for Average Vanishes Open Cell Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageVanishesOpenCellStatement.lean

import Mathlib
import Definitions.hex_d4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesOpenCell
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


