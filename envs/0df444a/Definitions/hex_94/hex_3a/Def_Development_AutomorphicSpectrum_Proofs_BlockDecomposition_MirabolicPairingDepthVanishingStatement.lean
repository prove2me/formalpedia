-- Prove2me | Definitions.hex_94.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingDepthVanishingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingDepthVanishingStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:42:37.877439+00:00
-- url     : https://prove2.me/theorems/943ab841-8b8e-5c51-8129-2265388c3bb5
-- title:
--   Mirabolic Pairing Depth Vanishing Statement
-- statement:
--   Definitions and structural lemmas for Mirabolic Pairing Depth Vanishing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPairingDepthVanishingStatement.lean

import Mathlib
import Definitions.hex_78.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingDepthVanishing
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


