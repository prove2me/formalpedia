-- Prove2me | Definitions.hex_2f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionalPosOnSquaresEqSumOfSquares
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionalPosOnSquaresEqSumOfSquares
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T13:21:19.198326+00:00
-- url     : https://prove2.me/theorems/2fb4810d-9798-5d22-9365-71da0a1df36d
-- title:
--   Functional Pos On Squares Eq Sum Of Squares
-- statement:
--   Definitions and structural lemmas for Functional Pos On Squares Eq Sum Of Squares, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionalPosOnSquaresEqSumOfSquares.lean

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulEqSumVecMulVecSpanningFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
namespace GlobalTheory.Poinc.SumSqFunctional
open Matrix
def quadR {r : ℕ} (L : Matrix (Fin r) (Fin r) ℤ) (v : Fin r → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * (L i j : ℝ) * v j
end GlobalTheory.Poinc.SumSqFunctional
namespace GlobalTheory.Poinc.SumSqFunctional
open Matrix
end GlobalTheory.Poinc.SumSqFunctional


