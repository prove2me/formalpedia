-- Prove2me | Definitions.hex_62.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedInvariantPairingCharacterStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedInvariantPairingCharacterStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:33:42.082172+00:00
-- url     : https://prove2.me/theorems/62890ab4-f6f3-5b4a-b9fb-f192d7663f43
-- title:
--   Twisted Invariant Pairing Character Statement
-- statement:
--   Definitions and structural lemmas for Twisted Invariant Pairing Character Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedInvariantPairingCharacterStatement.lean

import Mathlib
import Definitions.hex_8e.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedInvariantPairingCharacter
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair


