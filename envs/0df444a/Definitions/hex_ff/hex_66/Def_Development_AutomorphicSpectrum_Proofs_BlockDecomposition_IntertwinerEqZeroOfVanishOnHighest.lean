-- Prove2me | Definitions.hex_ff.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntertwinerEqZeroOfVanishOnHighest
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntertwinerEqZeroOfVanishOnHighest
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T18:08:11.432126+00:00
-- url     : https://prove2.me/theorems/ff66430c-606a-586a-925b-baa62312d824
-- title:
--   Intertwiner Eq Zero Of Vanish On Highest
-- statement:
--   Definitions and structural lemmas for Intertwiner Eq Zero Of Vanish On Highest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntertwinerEqZeroOfVanishOnHighest.lean

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_b9.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHighestWeightInInvariantSubmoduleStatement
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
namespace GlobalTheory.CompanionTheory.RealCountG
end GlobalTheory.CompanionTheory.RealCountG


