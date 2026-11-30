-- Prove2me | Definitions.hex_cd.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicStandardTournament
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicStandardTournament
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:04:22.477202+00:00
-- url     : https://prove2.me/theorems/cd2e1130-cafa-51b9-a5ce-c723d139272e
-- title:
--   Cyclic Standard Tournament
-- statement:
--   Definitions and structural lemmas for Cyclic Standard Tournament, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CyclicStandardTournament.lean

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
namespace GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights
variable {n : ℕ}
def t0 (a b : Fin n) : ℝ := if a < b then 1 else if b < a then -1 else 0
def tB (B : Finset (Fin n × Fin n)) (a b : Fin n) : ℝ :=
  t0 a b - 2 * (if (a, b) ∈ B then 1 else 0) + 2 * (if (b, a) ∈ B then 1 else 0)
structure IsT (t : Fin n → Fin n → ℝ) : Prop where
  diag : ∀ a, t a a = 0
  anti : ∀ a b, t b a = - t a b
  pm : ∀ a b, a ≠ b → t a b = 1 ∨ t a b = -1
def cyc (t : Fin n → Fin n → ℝ) (a b c : Fin n) : ℝ := t a b * t a c + t b c * t b a + t c a * t c b
end GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights


