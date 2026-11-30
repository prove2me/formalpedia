-- Prove2me | Definitions.hex_ee.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedTraceWeylCharacterStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedTraceWeylCharacterStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:04:54.756132+00:00
-- url     : https://prove2.me/theorems/eedfdf00-d199-58ce-9902-34f83cef2900
-- title:
--   Twisted Trace Weyl Character Statement
-- statement:
--   Definitions and structural lemmas for Twisted Trace Weyl Character Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedTraceWeylCharacterStatement.lean

import Mathlib
import Definitions.hex_01.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedTraceWeylCharacter
import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG


