-- Prove2me | Definitions.hex_ff.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientContinuousStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientContinuousStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:29:10.030955+00:00
-- url     : https://prove2.me/theorems/ff489f4c-c53c-5a55-a74b-5a0e2c823a05
-- title:
--   Mirabolic Coefficient Continuous Statement
-- statement:
--   Definitions and structural lemmas for Mirabolic Coefficient Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCoefficientContinuousStatement.lean

import Mathlib
import Definitions.hex_83.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientContinuous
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


