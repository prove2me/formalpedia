-- Prove2me | Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T17:55:57.158614+00:00
-- url     : https://prove2.me/theorems/2d0549a9-9aee-5289-aa97-a061385f180a
-- title:
--   Dominant Eq Of Norm Ge
-- statement:
--   Definitions and structural lemmas for Dominant Eq Of Norm Ge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
namespace GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}
def ex (f : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then f ⟨i, h⟩ else 0
end GlobalTheory.CompanionTheory.RealCount.LemmaH
namespace GlobalTheory.CompanionTheory.RealCount
end GlobalTheory.CompanionTheory.RealCount


