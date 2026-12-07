-- Prove2me | Definitions.hex_a0.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CtGrowthStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CtGrowthStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T21:19:20.615063+00:00
-- url     : https://prove2.me/theorems/a0210d93-e844-5ce1-86cc-ddbba2946fa1
-- title:
--   Ct Growth Statement
-- statement:
--   Definitions and structural lemmas for Ct Growth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CtGrowthStatement.lean

import Mathlib
import Definitions.hex_c0.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CtGrowth
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin


