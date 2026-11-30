-- Prove2me | Definitions.hex_10.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorExtensionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorExtensionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:43:58.62636+00:00
-- url     : https://prove2.me/theorems/103518c5-c029-54d5-b0ec-f518b40f332d
-- title:
--   Mirabolic Pairing Conductor Extension Statement
-- statement:
--   Definitions and structural lemmas for Mirabolic Pairing Conductor Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPairingConductorExtensionStatement.lean

import Mathlib
import Definitions.hex_7f.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorExtension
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


