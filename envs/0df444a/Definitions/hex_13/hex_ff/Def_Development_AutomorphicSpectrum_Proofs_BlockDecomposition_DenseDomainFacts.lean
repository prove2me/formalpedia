-- Prove2me | Definitions.hex_13.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDomainFacts
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDomainFacts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:55:11.934003+00:00
-- url     : https://prove2.me/theorems/13ff4d6a-af44-5181-b99e-42bfb7c2d2d5
-- title:
--   Dense Domain Facts
-- statement:
--   Definitions and structural lemmas for Dense Domain Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseDomainFacts.lean

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
namespace GlobalTheory.CompanionTheory.DenseCpt
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CompanionTheory.DenseCpt


