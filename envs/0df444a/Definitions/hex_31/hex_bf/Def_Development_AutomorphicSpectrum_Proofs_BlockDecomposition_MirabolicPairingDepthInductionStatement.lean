-- Prove2me | Definitions.hex_31.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingDepthInductionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingDepthInductionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:51:56.179083+00:00
-- url     : https://prove2.me/theorems/31bffecf-7fa3-5875-aaf1-64019d59d506
-- title:
--   Mirabolic Pairing Depth Induction Statement
-- statement:
--   Definitions and structural lemmas for Mirabolic Pairing Depth Induction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPairingDepthInductionStatement.lean

import Mathlib
import Definitions.hex_64.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingDepthInduction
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


