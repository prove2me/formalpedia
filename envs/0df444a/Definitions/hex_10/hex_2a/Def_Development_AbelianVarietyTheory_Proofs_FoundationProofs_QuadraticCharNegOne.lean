-- Prove2me | Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:46:22.897366+00:00
-- url     : https://prove2.me/theorems/102a41d4-e75f-584e-910d-214015f23be1
-- title:
--   Quadratic Char Neg One
-- statement:
--   Definitions and structural lemmas for Quadratic Char Neg One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
namespace GlobalTheory.NormSign
def EvenSq (d : ℕ) [Fact d.Prime] (m : ℕ) : Prop :=
  ∃ k u : ℕ, m = d ^ (2 * k) * u ∧ quadraticChar (ZMod d) u = 1
noncomputable def part {R : Ranks} (H : Host R) (t : H.E) (u : G0) : H.E :=
  ∏ h : R.MA, H.sigmaOf (u, h) t
end GlobalTheory.NormSign


