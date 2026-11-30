-- Prove2me | Definitions.hex_7c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirOperatorFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirOperatorFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:05:02.043964+00:00
-- url     : https://prove2.me/theorems/7cb4ea31-cd3f-5b46-8269-466ff7092848
-- title:
--   Casimir Operator Formula
-- statement:
--   Definitions and structural lemmas for Casimir Operator Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirOperatorFormula.lean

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
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
namespace GlobalTheory.CompanionTheory.Casimir
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end GlobalTheory.CompanionTheory.Casimir


