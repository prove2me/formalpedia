-- Prove2me | Definitions.hex_65.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearOrbitFiniteStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearOrbitFiniteStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:33:17.336444+00:00
-- url     : https://prove2.me/theorems/65ecd8a4-b68b-5dbd-ac7f-f68807d8203d
-- title:
--   Shear Orbit Finite Statement
-- statement:
--   Definitions and structural lemmas for Shear Orbit Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShearOrbitFiniteStatement.lean

import Mathlib
import Definitions.hex_b0.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearOrbitFinite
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


