-- Prove2me | Definitions.hex_a5.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:27:35.805377+00:00
-- url     : https://prove2.me/theorems/a59e3cff-7415-5712-bfd3-b735c4b12010
-- title:
--   Cone No Second Weights
-- statement:
--   Definitions and structural lemmas for Cone No Second Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean

import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Finset
namespace GlobalTheory.CompanionTheory.ConeSecondWeights
variable {n : ℕ}
def sgn0 (a b : Fin n) : ℝ := if a < b then 1 else if b < a then -1 else 0
def triT (a b c : Fin n) : ℝ := if a = b ∧ b = c then 0 else 1
def tri (e : Fin n → Fin n → ℝ) (a b c : Fin n) : ℝ :=
  e a b * e a c + e b a * e b c + e c a * e c b
def sgnB (B : Finset (Fin n × Fin n)) (a b : Fin n) : ℝ :=
  sgn0 a b - 2 * ((if (a, b) ∈ B then 1 else 0) - (if (b, a) ∈ B then 1 else 0))
end GlobalTheory.CompanionTheory.ConeSecondWeights


