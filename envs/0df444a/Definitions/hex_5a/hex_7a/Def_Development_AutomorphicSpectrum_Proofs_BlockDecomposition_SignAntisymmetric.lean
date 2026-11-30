-- Prove2me | Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:04:21.777015+00:00
-- url     : https://prove2.me/theorems/5a7a76ae-ef5d-5a5b-9ccd-0053eb57c556
-- title:
--   Sign Antisymmetric
-- statement:
--   Definitions and structural lemmas for Sign Antisymmetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignAntisymmetric.lean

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
namespace GlobalTheory.CompanionTheory.RealMult.Short
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (dot nsq)
variable {n : ℕ}
def s0 (a b : Fin n) : ℝ := if a < b then 1 else if b < a then -1 else 0
def mB (B : Finset (Fin n × Fin n)) (a b : Fin n) : ℝ := if (a, b) ∈ B then 1 else 0
def sg (B : Finset (Fin n × Fin n)) (a b : Fin n) : ℝ := s0 a b - 2 * mB B a b + 2 * mB B b a
end GlobalTheory.CompanionTheory.RealMult.Short
namespace GlobalTheory.CompanionTheory.RealMult
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (dot nsq)
open Short
end GlobalTheory.CompanionTheory.RealMult


