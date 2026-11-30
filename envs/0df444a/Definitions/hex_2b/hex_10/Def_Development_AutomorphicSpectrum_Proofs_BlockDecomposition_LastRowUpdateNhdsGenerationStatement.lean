-- Prove2me | Definitions.hex_2b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowUpdateNhdsGenerationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowUpdateNhdsGenerationStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T07:36:52.385576+00:00
-- url     : https://prove2.me/theorems/2b100ceb-8289-557a-8342-bb92b007e4dc
-- title:
--   Last Row Update Nhds Generation Statement
-- statement:
--   Definitions and structural lemmas for Last Row Update Nhds Generation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LastRowUpdateNhdsGenerationStatement.lean

import Mathlib
import Definitions.hex_0b.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowUpdateNhdsGeneration
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO Topology
open scoped TensorProduct


