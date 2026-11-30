-- Prove2me | Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:01:36.551518+00:00
-- url     : https://prove2.me/theorems/25a2a574-2d4c-52b3-a57b-92d713d1efc1
-- title:
--   Harmonic Of Norm Bound
-- statement:
--   Definitions and structural lemmas for Harmonic Of Norm Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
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
namespace GlobalTheory.CompanionTheory.RealCountG.LemmaHG
open GlobalTheory.CompanionTheory.RealCount.LemmaH
def cnt (S : Finset ℕ) (p j : ℕ) : ℕ := (S.filter fun a => p ≤ a ∧ a < j).card
variable {n : ℕ}
end GlobalTheory.CompanionTheory.RealCountG.LemmaHG
namespace GlobalTheory.CompanionTheory.RealCountG
end GlobalTheory.CompanionTheory.RealCountG


