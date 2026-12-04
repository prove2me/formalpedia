-- Prove2me | Definitions.hex_b2.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralizerCompactReductionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralizerCompactReductionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:43:14.643361+00:00
-- url     : https://prove2.me/theorems/b2a66b7e-3983-50c8-bffe-5a29166b55ef
-- title:
--   Centralizer Compact Reduction Statement
-- statement:
--   Definitions and structural lemmas for Centralizer Compact Reduction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralizerCompactReductionStatement.lean

import Mathlib
import Definitions.hex_ad.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralizerCompactReduction
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise


